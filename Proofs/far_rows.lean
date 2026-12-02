import Tap.Statements
open Circuits
theorem Tap.far_rows : Tap.far_rows.Statement := by
  have all : farRows5.all (fun p => sym 0b111000 (bits 5 p.1) == p.2) = true := by decide +kernel
  exact fun p hp => beq_iff_eq.mp (List.all_eq_true.mp all p hp)
