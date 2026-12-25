import Geometry

namespace Lock
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem separators_ok : separators.all strictOK = true := by
  iterate 17
    apply chunk 12
    · decide +kernel
  decide +kernel

end Lock
