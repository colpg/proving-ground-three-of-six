import Cuts.tap_free_by_list
import Proofs.tap_normalize_pair
import Proofs.tap_listed_sound
-- The closing proof of cut tap_free_by_list: written from names, and judged like any other answer.

theorem Tap.tap_free_sound : Tap.tap_free_sound.Statement := Tap.tap_free_by_list Tap.tap_normalize_pair Tap.tap_listed_sound
