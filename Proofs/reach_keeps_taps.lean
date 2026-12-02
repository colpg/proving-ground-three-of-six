import Cuts.reach_by_moves
import Proofs.move_inputs
import Proofs.move_sides
import Proofs.move_table
import Proofs.move_complement
import Proofs.move_gates
-- The closing proof of cut reach_by_moves: written from names, and judged like any other answer.

theorem Tap.reach_keeps_taps : Tap.reach_keeps_taps.Statement := Tap.reach_by_moves Tap.move_inputs Tap.move_sides Tap.move_table Tap.move_complement Tap.move_gates
