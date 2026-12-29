// Whether a TCP or UDP port is a well-known one: IANA's system ports, 0 to
// 1023.
fn well_known_port(port: u16) -> bool {
    return port < 1024;
}

fn main() {
    print(well_known_port(80), " ", well_known_port(1023), " ", well_known_port(1024), " ", well_known_port(65535));
}
