import Tap.Statements
open Circuits

theorem Tap.reach_by_moves (h1 : Tap.move_inputs.Statement) (h2 : Tap.move_sides.Statement) (h3 : Tap.move_table.Statement)
    (h4 : Tap.move_complement.Statement) (h5 : Tap.move_gates.Statement) :
    Tap.reach_keeps_taps.Statement := by
  intro n D D' w hr
  induction hr with
  | here gs => exact id
  | next hm _ ih =>
    intro ht
    apply ih
    cases hm with
    | inputs i j hi hj => exact h1 n _ i j w hi hj ht
    | sides k => exact h2 n _ k w ht
    | table k => exact h3 n _ k w ht
    | complement k hw hk => exact h4 n _ k w hw hk ht
    | gates k hw hk ha hb => exact h5 n _ k w hw hk ha hb ht
