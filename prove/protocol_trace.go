package prove

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// ProtocolTrace records zero-based ranks in the declared finite step domain.
// Each rank identifies a variant and its entire payload.
type ProtocolTrace struct {
	Actions []int64 `json:"actions"`
}

func traceResult(prior Result, trace ProtocolTrace, state liveState) Result {
	return Result{Name: prior.Name, Status: Refuted, Trace: &trace,
		Detail: fmt.Sprintf("invariant fails at the reachable state %s (%s); replayed action ranks %v", state.describe(), prior.Detail, trace.Actions)}
}

// ReplayProtocolTrace starts from the source initializers. It never consults
// the search graph or the optimized successor function. A supplied path
// takes no exploration budget. The final argument is retained for callers.
func ReplayProtocolTrace(model *compiler.SemanticModel, property string, trace ProtocolTrace, _ int) (string, error) {
	decl := invariantCandidates(model.Tree)[property]
	if decl == nil {
		return "", fmt.Errorf("%q is not a protocol invariant", property)
	}
	env, err := proofEnvironment(model)
	if err != nil {
		return "", err
	}
	st, err := replayProtocolTrace(model, env, decl, property, trace)
	if err != nil {
		return "", err
	}
	return st.describe(), nil
}

func replayProtocolTrace(model *compiler.SemanticModel, env *object.Environment, decl *ast.ProtocolDeclaration, property string, trace ProtocolTrace) (liveState, error) {
	p, err := newProtocolProjection(model, env, decl)
	if err != nil {
		return liveState{}, err
	}
	st := p.initial
	for i, rank := range trace.Actions {
		step, why := p.domains.valueAt(p.stepType, rank)
		if why != "" {
			return st, fmt.Errorf("action %d: %s", i, why)
		}
		next, legal, err := p.successor(st, step)
		if err != nil {
			return st, err
		}
		if !legal {
			return st, fmt.Errorf("action %d is illegal at %s", i, st.describe())
		}
		st = next
	}
	holds, err := p.holds(st, property)
	if err == nil && holds {
		err = fmt.Errorf("path does not end in a violation of %s", property)
	}
	return st, err
}

type protocolProjection struct {
	env      *object.Environment
	nans     object.NaNs
	prefix   string
	initial  liveState
	domains  *finiteDomains
	stepType typechecker.Type
}

func (p *protocolProjection) call(name string, args ...object.Object) (object.Object, error) {
	fn, ok := p.env.Get(name)
	if !ok {
		return nil, fmt.Errorf("missing %s", name)
	}
	out := applyTracked(fn, args, &p.nans)
	if p.nans.Observed() != 0 {
		return nil, fmt.Errorf("%s", observedIn(name, p.nans.TakeGlobal()))
	}
	if e, ok := out.(*object.Error); ok {
		return nil, fmt.Errorf("%s: %s", name, e.Message)
	}
	return out, nil
}

func newProtocolProjection(model *compiler.SemanticModel, env *object.Environment, decl *ast.ProtocolDeclaration) (*protocolProjection, error) {
	p := &protocolProjection{env: env, prefix: compiler.ProtocolPrefix(decl.Name.Value)}
	var err error
	p.initial.state, err = p.call(p.prefix + "_initial")
	if err != nil {
		return nil, err
	}
	if decl.Data != nil {
		p.initial.data, err = p.call(p.prefix + "_initial_data")
		if err != nil {
			return nil, err
		}
	}
	p.domains = newFiniteDomains(model.TypeChecker, env)
	p.stepType = model.TypeChecker.ParseTypeExpression(&ast.Identifier{Value: decl.Name.Value + "Step"})
	return p, nil
}

func (st liveState) args() []object.Object {
	if st.data == nil {
		return []object.Object{st.state}
	}
	return []object.Object{st.state, st.data}
}

func (p *protocolProjection) successor(st liveState, step object.Object) (liveState, bool, error) {
	args := append(st.args(), step)
	out, err := p.call(p.prefix+"_legal", args...)
	if err != nil {
		return st, false, err
	}
	legal, ok := out.(*object.Boolean)
	if !ok {
		return st, false, fmt.Errorf("legality is not Boolean")
	}
	if !legal.Value {
		return st, false, nil
	}
	if st.data != nil {
		buffer := &object.Array{Elements: []object.Object{deepCopy(st.data)}}
		args[1] = &object.View{Array: buffer, Len: 1, Writable: true}
		st.state, err = p.call(p.prefix+"_next", args...)
		st.data = buffer.Elements[0]
	} else {
		st.state, err = p.call(p.prefix+"_next", args...)
	}
	return st, true, err
}

func (p *protocolProjection) holds(st liveState, property string) (bool, error) {
	out, err := p.call(property, st.args()...)
	if err != nil {
		return false, err
	}
	holds, ok := out.(*object.Boolean)
	if !ok {
		return false, fmt.Errorf("property did not return Bool")
	}
	return holds.Value, nil
}
