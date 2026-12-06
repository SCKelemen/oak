package compiler

import (
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// ProtocolNamed finds in an elaborated program the protocol that a command
// or a tool names: `Name` is a protocol of the root package, and `q.Name`
// one of the package the root binds `q` to, a module nested in it
// (docs/spec/83-modules.md section 3.5) or a package it imports under
// that name, and so on through the packages a longer name passes
// (`a.b.Name`). A package the root binds no name to, one it imports
// selectively or opens, or one another package imports, is named by its
// import path: `example.com/app/m.Name`.
//
// It is the declaration the program was built from, which the lowering
// keeps beside the tree (Protocols), so that a reader of the protocol and
// of its theorems (InvariantTheorems) reads one program
// (docs/spec/112-protocols.md section 4, library request D105).
//
// A protocol is its package's: the root's own name for one does not name a
// package's, and two packages may each declare one of a name.
func ProtocolNamed(tree *SyntaxTree, name string) *ast.ProtocolDeclaration {
	if tree == nil || tree.Root == nil {
		return nil
	}
	path, protocol := "", name
	if tree.Modules != nil {
		path = tree.Modules.RootPackage
	}
	if dot := strings.LastIndexByte(name, '.'); dot >= 0 {
		if tree.Modules == nil {
			return nil
		}
		prefix, found := name[:dot], false
		protocol = name[dot+1:]
		if path, found = boundPackage(tree.Modules, prefix); !found {
			for _, loaded := range tree.Modules.Packages {
				if loaded == prefix {
					path, found = loaded, true
				}
			}
		}
		if !found {
			return nil
		}
	}
	for _, decl := range Protocols(tree) {
		if decl != nil && decl.Name != nil && ProtocolName(decl) == protocol && protocolDeclaredIn(tree, decl) == path {
			return decl
		}
	}
	return nil
}

// boundPackage is the package a chain of qualifiers names from the root:
// each is a name the package before it binds to a package, a nested
// module's or an import's.
func boundPackage(info *ModuleInfo, qualifiers string) (string, bool) {
	path := info.RootPackage
	for _, qualifier := range strings.Split(qualifiers, ".") {
		next, bound := "", false
		for _, binding := range info.Qualifiers[path] {
			if binding.Alias == qualifier {
				next, bound = binding.Package, true
			}
		}
		if !bound {
			return "", false
		}
		path = next
	}
	return path, true
}

// protocolDeclaredIn is the path of the package that declares a protocol:
// the one its declaration was read in, whichever names its projections
// took (a protocol whose step carries another package's refinement keeps
// the names of the whole build, and is its package's all the same).
func protocolDeclaredIn(tree *SyntaxTree, decl *ast.ProtocolDeclaration) string {
	if tree.Modules == nil {
		return ""
	}
	if path := packageContext(decl.Name.Token.SemanticContext); path != "" {
		return path
	}
	return tree.Modules.RootPackage
}
