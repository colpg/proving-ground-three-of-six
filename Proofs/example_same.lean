import Tap.Statements
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
theorem Tap.example_same : Tap.example_same.Statement := by decide +kernel
