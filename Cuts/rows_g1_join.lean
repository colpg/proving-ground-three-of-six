import Tap.Statements
open Circuits

theorem Tap.rows_g1_join (h1 : Tap.rows_12.Statement) (h2 : Tap.rows_13.Statement) (h3 : Tap.rows_14.Statement) (h4 : Tap.rows_15.Statement) (h5 : Tap.rows_16.Statement) (h6 : Tap.rows_17.Statement) (h7 : Tap.rows_18.Statement) (h8 : Tap.rows_19.Statement) (h9 : Tap.rows_20.Statement) (h10 : Tap.rows_21.Statement) (h11 : Tap.rows_22.Statement) (h12 : Tap.rows_23.Statement) :
    Tap.rows_g1.Statement := by
  show group1.all (fun c => c.all blockFree) = true
  simp only [group1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
