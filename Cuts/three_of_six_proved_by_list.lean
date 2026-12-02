import Tap.Statements
open Circuits

theorem Tap.three_of_six_proved_by_list (h1 : Tap.three_of_six_exact.Statement) (h2 : Tap.list_complete.Statement)
    (h3 : Tap.two_of_five_low.Statement) :
    Tap.three_of_six_proved.Statement :=
  h1 h2 h3
