import Tap.Statements
open Circuits

theorem Tap.rows_g3_join (h1 : Tap.rows_36.Statement) (h2 : Tap.rows_37.Statement) (h3 : Tap.rows_38.Statement) (h4 : Tap.rows_39.Statement) (h5 : Tap.rows_40.Statement) (h6 : Tap.rows_41.Statement) (h7 : Tap.rows_42.Statement) (h8 : Tap.rows_43.Statement) :
    Tap.rows_g3.Statement := by
  show group3.all (fun c => c.all blockFree) = true
  simp only [group3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
