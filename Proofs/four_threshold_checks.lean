import Tap.Statements
open Circuits
namespace TapFourBase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part0_ok : part0.all safe = true := by decide +kernel
theorem part1_ok : part1.all safe = true := by decide +kernel
theorem part2_ok : part2.all safe = true := by decide +kernel
theorem part3_ok : part3.all safe = true := by decide +kernel
theorem part4_ok : part4.all safe = true := by decide +kernel
theorem part5_ok : part5.all safe = true := by decide +kernel
theorem part6_ok : part6.all safe = true := by decide +kernel
theorem part7_ok : part7.all safe = true := by decide +kernel
theorem part8_ok : part8.all safe = true := by decide +kernel
theorem part9_ok : part9.all safe = true := by decide +kernel
theorem part10_ok : part10.all safe = true := by decide +kernel
theorem part11_ok : part11.all safe = true := by decide +kernel
theorem part12_ok : part12.all safe = true := by decide +kernel
theorem part13_ok : part13.all safe = true := by decide +kernel
theorem part14_ok : part14.all safe = true := by decide +kernel
theorem part15_ok : part15.all safe = true := by decide +kernel
theorem part16_ok : part16.all safe = true := by decide +kernel
theorem part17_ok : part17.all safe = true := by decide +kernel
theorem part18_ok : part18.all safe = true := by decide +kernel
theorem part19_ok : part19.all safe = true := by decide +kernel
theorem part20_ok : part20.all safe = true := by decide +kernel
theorem part21_ok : part21.all safe = true := by decide +kernel
theorem part22_ok : part22.all safe = true := by decide +kernel
theorem part23_ok : part23.all safe = true := by decide +kernel
theorem part24_ok : part24.all safe = true := by decide +kernel
theorem part25_ok : part25.all safe = true := by decide +kernel
theorem part26_ok : part26.all safe = true := by decide +kernel
theorem part27_ok : part27.all safe = true := by decide +kernel
theorem part28_ok : part28.all safe = true := by decide +kernel
theorem part29_ok : part29.all safe = true := by decide +kernel
theorem part30_ok : part30.all safe = true := by decide +kernel
theorem part31_ok : part31.all safe = true := by decide +kernel
theorem part32_ok : part32.all safe = true := by decide +kernel
theorem part33_ok : part33.all safe = true := by decide +kernel
theorem part34_ok : part34.all safe = true := by decide +kernel
theorem part35_ok : part35.all safe = true := by decide +kernel
theorem part36_ok : part36.all safe = true := by decide +kernel
theorem part37_ok : part37.all safe = true := by decide +kernel
theorem part38_ok : part38.all safe = true := by decide +kernel
theorem part39_ok : part39.all safe = true := by decide +kernel
theorem part40_ok : part40.all safe = true := by decide +kernel
theorem part41_ok : part41.all safe = true := by decide +kernel
theorem part42_ok : part42.all safe = true := by decide +kernel
theorem part43_ok : part43.all safe = true := by decide +kernel
theorem part44_ok : part44.all safe = true := by decide +kernel
theorem part45_ok : part45.all safe = true := by decide +kernel
theorem part46_ok : part46.all safe = true := by decide +kernel
theorem part47_ok : part47.all safe = true := by decide +kernel
theorem part48_ok : part48.all safe = true := by decide +kernel
theorem part49_ok : part49.all safe = true := by decide +kernel
theorem part50_ok : part50.all safe = true := by decide +kernel
theorem part51_ok : part51.all safe = true := by decide +kernel
theorem part52_ok : part52.all safe = true := by decide +kernel
theorem part53_ok : part53.all safe = true := by decide +kernel
theorem part54_ok : part54.all safe = true := by decide +kernel
theorem part55_ok : part55.all safe = true := by decide +kernel
theorem part56_ok : part56.all safe = true := by decide +kernel
theorem part57_ok : part57.all safe = true := by decide +kernel
theorem part58_ok : part58.all safe = true := by decide +kernel
theorem part59_ok : part59.all safe = true := by decide +kernel
theorem part60_ok : part60.all safe = true := by decide +kernel
theorem part61_ok : part61.all safe = true := by decide +kernel
theorem part62_ok : part62.all safe = true := by decide +kernel
theorem part63_ok : part63.all safe = true := by decide +kernel
end TapFourBase
open TapFourBase in
theorem Tap.four_threshold_checks : Tap.four_threshold_checks.Statement := by
  change rows.all safe = true
  simp only [rows,List.flatten_cons,List.flatten_nil,List.all_append,part0_ok, part1_ok, part2_ok, part3_ok, part4_ok, part5_ok, part6_ok, part7_ok, part8_ok, part9_ok, part10_ok, part11_ok, part12_ok, part13_ok, part14_ok, part15_ok, part16_ok, part17_ok, part18_ok, part19_ok, part20_ok, part21_ok, part22_ok, part23_ok, part24_ok, part25_ok, part26_ok, part27_ok, part28_ok, part29_ok, part30_ok, part31_ok, part32_ok, part33_ok, part34_ok, part35_ok, part36_ok, part37_ok, part38_ok, part39_ok, part40_ok, part41_ok, part42_ok, part43_ok, part44_ok, part45_ok, part46_ok, part47_ok, part48_ok, part49_ok, part50_ok, part51_ok, part52_ok, part53_ok, part54_ok, part55_ok, part56_ok, part57_ok, part58_ok, part59_ok, part60_ok, part61_ok, part62_ok, part63_ok,List.all_nil,Bool.and_self]

