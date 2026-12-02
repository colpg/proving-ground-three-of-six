import Cuts.tap_reduction_by_two_readers
import Proofs.tight_two_readers
import Proofs.splice_two_readers
-- The closing proof of cut tap_reduction_by_two_readers: written from names, and judged like any other answer.

theorem Tap.tap_reduction : Tap.tap_reduction.Statement := Tap.tap_reduction_by_two_readers Tap.tight_two_readers Tap.splice_two_readers
