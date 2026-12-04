import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_15914_aux

theorem edge : ∀ cu a wx : ZMod 3, cu - a + wx ≠ 0 → cu ≠ a - wx := by decide

theorem two : ∀ cu p q : ZMod 3, cu ≠ p → cu ≠ q → p ≠ q → cu = -(p + q) := by decide

theorem three : ∀ cu p q r : ZMod 3, cu ≠ p → cu ≠ q → cu ≠ r → p ≠ q → q ≠ r → p = r := by decide

end PEqualNP.Outside.L_lib_15914_aux

theorem PEqualNP.Outside.L_lib_15914 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ZMod 3)
  (F1 F2 : Finset (Fin n)) (f : Fin n → ZMod 3) (pa : Fin n → Option (ZMod 3)),
  let valid : Finset (Fin n) → (Fin n → ZMod 3) → Prop := fun F c =>
    (∀ u ∈ F, c u = f u) ∧ (∀ u v : Fin n, adj u v = true → c v - c u + w u v ≠ 0);
  let sound : (Fin n → ZMod 3) → Prop := fun c => ∀ u : Fin n, ∀ a : ZMod 3, pa u = some a → c u = a;
  (∀ c : Fin n → ZMod 3, valid F1 c → sound c →
    ∀ (u x y : Fin n) (a b : ZMod 3),
      adj x u = true → adj y u = true → pa x = some a → pa y = some b →
      a - w x u ≠ b - w y u → c u = -((a - w x u) + (b - w y u))) ∧
  (∀ (u x y z : Fin n) (a b d : ZMod 3),
    adj x u = true → adj y u = true → adj z u = true →
    pa x = some a → pa y = some b → pa z = some d →
    a - w x u ≠ b - w y u → b - w y u ≠ d - w z u → a - w x u ≠ d - w z u →
    ¬ ∃ c : Fin n → ZMod 3, valid F1 c ∧ sound c) ∧
  (F1 ⊆ F2 → (¬ ∃ c : Fin n → ZMod 3, valid F1 c) → (¬ ∃ c : Fin n → ZMod 3, valid F2 c)) := by
  intro n adj w F1 F2 f pa valid sound
  simp only [valid, sound]
  refine ⟨?_, ?_, ?_⟩
  · intro c hv hs u x y a b hxu hyu hpx hpy hne
    have e1 := hv.2 x u hxu
    have e2 := hv.2 y u hyu
    rw [hs x a hpx] at e1
    rw [hs y b hpy] at e2
    exact PEqualNP.Outside.L_lib_15914_aux.two _ _ _ (PEqualNP.Outside.L_lib_15914_aux.edge _ _ _ e1)
      (PEqualNP.Outside.L_lib_15914_aux.edge _ _ _ e2) hne
  · intro u x y z a b d hxu hyu hzu hpx hpy hpz h1 h2 h3 hex
    obtain ⟨c, hv, hs⟩ := hex
    have e1 := hv.2 x u hxu
    have e2 := hv.2 y u hyu
    have e3 := hv.2 z u hzu
    rw [hs x a hpx] at e1
    rw [hs y b hpy] at e2
    rw [hs z d hpz] at e3
    exact h3 <| PEqualNP.Outside.L_lib_15914_aux.three _ _ _ _ (PEqualNP.Outside.L_lib_15914_aux.edge _ _ _ e1)
      (PEqualNP.Outside.L_lib_15914_aux.edge _ _ _ e2) (PEqualNP.Outside.L_lib_15914_aux.edge _ _ _ e3) h1 h2
  · intro hsub hno hex
    obtain ⟨c, hv⟩ := hex
    exact hno ⟨c, fun u hu => hv.1 u (hsub hu), hv.2⟩
