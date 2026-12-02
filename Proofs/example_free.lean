import Tap.Statements
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
theorem Tap.example_free : Tap.example_free.Statement := by decide +kernel
