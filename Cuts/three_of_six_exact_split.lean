import Tap.Statements
open Circuits

theorem Tap.three_of_six_exact_split (h1 : Tap.up_six.Statement) (h2 : Tap.three_of_six.Statement) :
    Tap.three_of_six_exact.Statement :=
  fun hL h10 => ⟨h1, h2 hL h10⟩
