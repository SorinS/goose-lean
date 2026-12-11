// Direct C externs: no library string, so the C names the functions and the
// linker resolves them.
extern fn getpid() -> i32;
extern fn getppid() -> i32;

fn main() {
    let mine = getpid();
    let parent = getppid();
    if mine > 0 && parent > 0 && mine != parent { print("two pids"); } else { print("no pids"); }
}
