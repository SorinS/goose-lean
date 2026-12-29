// regen.sh: --all, for grid_cell_at: B2.2's rule keeps in C a function that
// calls a goose function its C would inline.

// The cell of index i in a grid of width columns: its row and column packed
// in one u32, row << 16 | col. One div gives both; a zero width panics.
fn grid_cell(i: u32, width: u32) -> u32 {
    let row = i / width;
    let col = i % width;
    return (row << 16) | col;
}

// The cell of index i in a grid whose first cell is at origin, packed the
// same way: a call of grid_cell, with origin kept across it.
fn grid_cell_at(i: u32, width: u32, origin: u32) -> u32 {
    return grid_cell(i, width) + origin;
}

fn main() {
    print(grid_cell(10, 3), " ", grid_cell_at(10, 3, 0x00020005));
}
