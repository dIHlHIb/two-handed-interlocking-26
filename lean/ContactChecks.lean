import Geometry

namespace Lock
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem contacts_ok : contacts.all contactOK = true := by
  iterate 9
    apply chunk 12
    · decide +kernel
  decide +kernel

end Lock
