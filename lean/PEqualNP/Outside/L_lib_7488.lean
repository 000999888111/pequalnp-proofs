import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_7488

end PEqualNP.Outside.L_lib_7488

theorem PEqualNP.Outside.L_lib_7488 : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) (a b : Fin n),
  (∀ x : Fin n, ¬adj x x) →
  (∀ x y : Fin n, adj x y → adj y x) →
  (∀ x y z : Fin n, adj x y → adj y z → ¬adj x z) →
  (∀ u v w x : Fin n, u ≠ w → v ≠ x → adj u v → adj v w → adj w x → ¬adj x u) →
  ¬adj a b →
  let q : Fin n → Fin n := fun x => if x = b then a else x
  let adjQ : Fin n → Fin n → Prop := fun x y => x ≠ y ∧ ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v
  ∀ z u y w : Fin n, u ≠ w → adjQ z u → adjQ z y → adjQ z w → adjQ u y → ¬adjQ y w := by
  intro n adj a b _ symmetric triangle fourCycle _ q adjQ z u y w huw hzu hzy hzw huy hyw
  have fixed {x t : Fin n} (hx : x ≠ a) (ht : q t = x) : t = x := by
    by_cases hb : t = b
    · simp only [q, if_pos hb] at ht
      exact (hx ht.symm).elim
    · simpa only [q, if_neg hb] using ht
  have fiber {t : Fin n} (ht : q t = a) : t = a ∨ t = b := by
    by_cases hb : t = b
    · exact Or.inr hb
    · exact Or.inl (by simpa only [q, if_neg hb] using ht)
  have original {x v : Fin n} (hx : x ≠ a) (hv : v ≠ a)
      (h : adjQ x v) : adj x v := by
    obtain ⟨_, s, t, hs, ht, hst⟩ := h
    simpa only [fixed hx hs, fixed hv ht] using hst
  have reverse {x v : Fin n} (h : adjQ x v) : adjQ v x := by
    obtain ⟨hne, s, t, hs, ht, hst⟩ := h
    exact ⟨hne.symm, t, s, ht, hs, symmetric s t hst⟩
  have liftCenter {x : Fin n} (h : adjQ a x) :
      ∃ p : Fin n, q p = a ∧ adj p x := by
    obtain ⟨hne, p, t, hp, ht, hpt⟩ := h
    exact ⟨p, hp, fixed hne.symm ht ▸ hpt⟩
  have atCenter {v s t : Fin n} (hst : s ≠ t)
      (hv : adjQ a v) (hs : adjQ a s) (ht : adjQ a t)
      (hsv : adjQ s v) (hvt : adjQ v t) : False := by
    have esv := original hs.1.symm hv.1.symm hsv
    have evt := original hv.1.symm ht.1.symm hvt
    obtain ⟨p, hp, epv⟩ := liftCenter hv
    obtain ⟨l, hl, els⟩ := liftCenter hs
    obtain ⟨r, hr, ert⟩ := liftCenter ht
    have hlp : l ≠ p := fun h => triangle p s v (h ▸ els) esv epv
    have hrp : r ≠ p := fun h =>
      triangle p t v (h ▸ ert) (symmetric v t evt) epv
    have hlr : l = r := by
      rcases fiber hp with hpa | hpb
      · exact ((fiber hl).resolve_left (fun h => hlp (h.trans hpa.symm))).trans
          ((fiber hr).resolve_left (fun h => hrp (h.trans hpa.symm))).symm
      · exact ((fiber hl).resolve_right (fun h => hlp (h.trans hpb.symm))).trans
          ((fiber hr).resolve_right (fun h => hrp (h.trans hpb.symm))).symm
    have hlv : l ≠ v := fun h => by
      obtain ⟨hne, _, k, _, hk, _⟩ := hv
      have hkl : k = l := (fixed hne.symm hk).trans h.symm
      exact hne (hl.symm.trans ((congrArg q hkl).symm.trans hk))
    have etl : adj t l := hlr.symm ▸ symmetric r t ert
    exact fourCycle l s v t hlv hst els esv evt etl
  by_cases hz : z = a
  · subst z
    exact atCenter huw hzy hzu hzw huy hyw
  by_cases hy : y = a
  · subst y
    exact atCenter huw (reverse hzy) (reverse huy) hyw (reverse hzu) hzw
  by_cases hu : u = a
  · have hw : w ≠ a := fun h => huw (hu.trans h.symm)
    exact triangle z y w (original hz hy hzy) (original hy hw hyw) (original hz hw hzw)
  · exact triangle z u y (original hz hu hzu) (original hu hy huy) (original hz hy hzy)
