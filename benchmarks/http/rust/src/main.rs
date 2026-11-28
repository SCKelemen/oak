use std::{env, error::Error, io::Read};

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = env::args().collect();
    let url = &args[1];
    let post = args[2] == "POST";
    let size: usize = args[3].parse()?;
    let count: usize = args[4].parse()?;
    let config = ureq::Agent::config_builder()
        .timeout_global(Some(std::time::Duration::from_secs(30)))
        .build();
    let agent = ureq::Agent::new_with_config(config);
    let payload = vec![0u8; size];
    let mut dst = vec![0u8; size + 1];
    for _ in 0..count {
        let mut resp = if post {
            agent.post(url).send(payload.as_slice())?
        } else {
            agent.get(url).call()?
        };
        assert_eq!(resp.status(), 200);
        let mut body = resp.body_mut().as_reader();
        body.read_exact(&mut dst[..size])?;
        assert_eq!(body.read(&mut dst[size..])?, 0);
        assert_eq!((dst[0], dst[size - 1]), (42, 42));
    }
    Ok(())
}
