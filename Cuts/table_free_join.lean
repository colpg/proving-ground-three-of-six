import Tap.Statements
open Circuits

theorem Tap.table_free_join (h1 : Tap.rows_g0.Statement) (h2 : Tap.rows_g1.Statement) (h3 : Tap.rows_g2.Statement) (h4 : Tap.rows_g3.Statement) :
    Tap.table_free.Statement := by
  show chunks.all (fun c => c.all blockFree) = true
  simp only [chunks, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
