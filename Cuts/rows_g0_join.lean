import Tap.Statements
open Circuits

theorem Tap.rows_g0_join (h1 : Tap.rows_00.Statement) (h2 : Tap.rows_01.Statement) (h3 : Tap.rows_02.Statement) (h4 : Tap.rows_03.Statement) (h5 : Tap.rows_04.Statement) (h6 : Tap.rows_05.Statement) (h7 : Tap.rows_06.Statement) (h8 : Tap.rows_07.Statement) (h9 : Tap.rows_08.Statement) (h10 : Tap.rows_09.Statement) (h11 : Tap.rows_10.Statement) (h12 : Tap.rows_11.Statement) :
    Tap.rows_g0.Statement := by
  show group0.all (fun c => c.all blockFree) = true
  simp only [group0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
