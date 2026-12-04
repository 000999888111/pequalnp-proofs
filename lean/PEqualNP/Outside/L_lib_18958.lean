import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_18958 :
  ∀ (a x b y u v w : ZMod 3),
    a ≠ x → x ≠ b → b ≠ y → y ≠ a →
    a ≠ u → x ≠ u → b ≠ v → y ≠ v →
    u ≠ v → u ≠ w → v ≠ w →
    w + x + y = 0 := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
