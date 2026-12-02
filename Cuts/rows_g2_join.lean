import Tap.Statements
open Circuits

theorem Tap.rows_g2_join (h1 : Tap.rows_24.Statement) (h2 : Tap.rows_25.Statement) (h3 : Tap.rows_26.Statement) (h4 : Tap.rows_27.Statement) (h5 : Tap.rows_28.Statement) (h6 : Tap.rows_29.Statement) (h7 : Tap.rows_30.Statement) (h8 : Tap.rows_31.Statement) (h9 : Tap.rows_32.Statement) (h10 : Tap.rows_33.Statement) (h11 : Tap.rows_34.Statement) (h12 : Tap.rows_35.Statement) :
    Tap.rows_g2.Statement := by
  show group2.all (fun c => c.all blockFree) = true
  simp only [group2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
