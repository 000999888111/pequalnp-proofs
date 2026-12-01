import Mathlib.Data.ZMod.Basic
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5270 : (∀ (p : ℕ), 2 ≤ p →
  ∀ (A X B R : Type), Finite A → Finite X → Finite B → Finite R →
    ∀ (actA : ZMod p → A → A) (actX : ZMod p → X → X)
      (actB : ZMod p → B → B) (actR : ZMod p → R → R)
      (step : A → X → B → Prop),
      let isTorsor {T : Type} (act : ZMod p → T → T) : Prop :=
        Nonempty T ∧ (∀ x, act 0 x = x) ∧
        (∀ (s t : ZMod p) x, act (s + t) x = act s (act t x)) ∧
        (∀ x y, ∃! t : ZMod p, act t x = y)
      let orbit {T U : Type} (actT : ZMod p → T → T) (actU : ZMod p → U → U)
          (a : T) (b : U) : Set (T × U) :=
        {z | ∃ t : ZMod p, z = (actT t a, actU (-t) b)}
      let shiftLeft {T U : Type} (actT : ZMod p → T → T) (s : ZMod p)
          (u : Set (T × U)) : Set (T × U) :=
        Set.image (fun z : T × U => (actT s z.1, z.2)) u
      let inOrbit (u : A) (r : R) : Set (A × R) := orbit actA actR u r
      let outOrbit (b : B) (r : R) : Set (B × R) := orbit actB actR b r
      let isInOrbit (w : Set (A × R)) : Prop := ∃ u r, w = inOrbit u r
      let isOutOrbit (v : Set (B × R)) : Prop := ∃ b r, v = outOrbit b r
      let lift (w : Set (A × R)) (a : X) (v : Set (B × R)) : Prop :=
        ∃ u b r, (u, r) ∈ w ∧ step u a b ∧ (b, r) ∈ v
      isTorsor actA → isTorsor actX → isTorsor actB → isTorsor actR →
        (∀ u a, ∃! b, step u a b) →
        (∀ u a b (s : ZMod p), step u (actX s a) (actB s b) ↔ step u a b) →
        (∀ u a b (s : ZMod p), step (actA s u) a (actB s b) ↔ step u a b) →
        (∀ w, isInOrbit w → ∀ a, ∃! v, isOutOrbit v ∧ lift w a v) ∧
        (∀ u a b r, step u a b → lift (inOrbit u r) a (outOrbit b r)) ∧
        (∀ w v a (s : ZMod p), isInOrbit w → isOutOrbit v →
          let shiftedV := shiftLeft actB s v
          let shiftedW := shiftLeft actA s w
          isOutOrbit shiftedV ∧ isInOrbit shiftedW ∧
            (lift w (actX s a) shiftedV ↔ lift w a v) ∧
            (lift shiftedW a shiftedV ↔ lift w a v)) ∧
        ((∃ w, isInOrbit w) ∧ (∀ w, isInOrbit w → shiftLeft actA 0 w = w) ∧
          (∀ (s t : ZMod p) w, isInOrbit w → shiftLeft actA (s + t) w = shiftLeft actA s (shiftLeft actA t w)) ∧
          (∀ w1 w2, isInOrbit w1 → isInOrbit w2 → ∃! s : ZMod p, shiftLeft actA s w1 = w2)) ∧
        ((∃ v, isOutOrbit v) ∧ (∀ v, isOutOrbit v → shiftLeft actB 0 v = v) ∧
          (∀ (s t : ZMod p) v, isOutOrbit v → shiftLeft actB (s + t) v = shiftLeft actB s (shiftLeft actB t v)) ∧
          (∀ v1 v2, isOutOrbit v1 → isOutOrbit v2 → ∃! s : ZMod p, shiftLeft actB s v1 = v2))) := by
  intro p _ A X B R _ _ _ _ actA actX actB actR step
  dsimp only
  intro hTA hTX hTB hTR hstep hEqX hEqA
  have mem_self : ∀ {T U : Type} {actT : ZMod p → T → T} {actU : ZMod p → U → U}
      (_ : ∀ x, actT 0 x = x) (_ : ∀ y, actU 0 y = y) (a : T) (b : U),
      (a, b) ∈ ({z : T × U | ∃ t : ZMod p, z = (actT t a, actU (-t) b)} : Set (T × U)) := by
    intro T U actT actU hT0 hU0 a b
    exact ⟨0, by rw [neg_zero, hT0, hU0]⟩
  have orbit_eq : ∀ {T U : Type} {actT : ZMod p → T → T} {actU : ZMod p → U → U}
      (_ : ∀ (s t : ZMod p) x, actT (s + t) x = actT s (actT t x))
      (_ : ∀ (s t : ZMod p) y, actU (s + t) y = actU s (actU t y))
      {a a' : T} {b b' : U},
      (a', b') ∈ ({z : T × U | ∃ t : ZMod p, z = (actT t a, actU (-t) b)} : Set (T × U)) →
      ({z : T × U | ∃ t : ZMod p, z = (actT t a', actU (-t) b')} : Set (T × U)) =
        {z : T × U | ∃ t : ZMod p, z = (actT t a, actU (-t) b)} := by
    intro T U actT actU hTadd hUadd a a' b b' hmem
    obtain ⟨t0, ht0⟩ := hmem
    have ha' : a' = actT t0 a := congrArg Prod.fst ht0
    have hb' : b' = actU (-t0) b := congrArg Prod.snd ht0
    ext ⟨x, y⟩
    constructor
    · rintro ⟨t, h⟩
      refine ⟨t + t0, ?_⟩
      rw [h, ha', hb', ← hTadd, ← hUadd, neg_add]
    · rintro ⟨t, h⟩
      refine ⟨t - t0, ?_⟩
      rw [h, ha', hb', ← hTadd, ← hUadd]
      have h1 : t - t0 + t0 = t := sub_add_cancel t t0
      have h2 : -(t - t0) + -t0 = -t := by rw [neg_sub, sub_eq_add_neg, add_comm t0 (-t), add_assoc, add_neg_cancel, add_zero]
      rw [h1, h2]
  have shift_orbit : ∀ {T U : Type} {actT : ZMod p → T → T} {actU : ZMod p → U → U}
      (_ : ∀ (s t : ZMod p) x, actT (s + t) x = actT s (actT t x))
      (s : ZMod p) (a : T) (b : U),
      Set.image (fun z : T × U => (actT s z.1, z.2))
        {z : T × U | ∃ t : ZMod p, z = (actT t a, actU (-t) b)} =
      {z : T × U | ∃ t : ZMod p, z = (actT t (actT s a), actU (-t) b)} := by
    intro T U actT actU hTadd s a b
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨x0, y0⟩, ⟨t, h1⟩, h2⟩
      have hx0 : x0 = actT t a := congrArg Prod.fst h1
      have hy0 : y0 = actU (-t) b := congrArg Prod.snd h1
      have hx : actT s x0 = x := congrArg Prod.fst h2
      have hy : y0 = y := congrArg Prod.snd h2
      refine ⟨t, ?_⟩
      apply Prod.ext
      · rw [← hx, hx0, ← hTadd, add_comm s t, hTadd]
      · rw [← hy, hy0]
    · rintro ⟨t, h⟩
      refine ⟨(actT t a, actU (-t) b), ⟨t, rfl⟩, ?_⟩
      rw [h]
      apply Prod.ext
      · dsimp only
        rw [← hTadd, add_comm s t, hTadd]
      · rfl
  have orbit_torsor : ∀ {T : Type} (actT : ZMod p → T → T),
      (Nonempty T ∧ (∀ x, actT 0 x = x) ∧
        (∀ (s t : ZMod p) x, actT (s + t) x = actT s (actT t x)) ∧
        (∀ x y, ∃! t : ZMod p, actT t x = y)) →
      let orb (a : T) (r : R) : Set (T × R) := {z | ∃ t : ZMod p, z = (actT t a, actR (-t) r)}
      let isOrb (w : Set (T × R)) : Prop := ∃ a r, w = orb a r
      let sh (s : ZMod p) (w : Set (T × R)) : Set (T × R) := Set.image (fun z : T × R => (actT s z.1, z.2)) w
      (∃ w, isOrb w) ∧ (∀ w, isOrb w → sh 0 w = w) ∧
        (∀ (s t : ZMod p) w, isOrb w → sh (s + t) w = sh s (sh t w)) ∧
        (∀ w1 w2, isOrb w1 → isOrb w2 → ∃! s : ZMod p, sh s w1 = w2) := by
    intro T actT hTT
    dsimp only
    obtain ⟨hTne, hT0, hTadd, hTuniq⟩ := hTT
    obtain ⟨hRne, hR0, hRadd, hRuniq⟩ := hTR
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨{z | ∃ t : ZMod p, z = (actT t (Classical.choice hTne), actR (-t) (Classical.choice hRne))},
        Classical.choice hTne, Classical.choice hRne, rfl⟩
    · rintro w ⟨a, r, rfl⟩
      rw [shift_orbit hTadd 0 a r, hT0]
    · rintro s t w ⟨a, r, rfl⟩
      rw [shift_orbit hTadd (s + t) a r, shift_orbit hTadd t a r, shift_orbit hTadd s (actT t a) r, hTadd]
    · rintro w1 w2 ⟨a1, r1, rfl⟩ ⟨a2, r2, rfl⟩
      obtain ⟨tr, htr, _⟩ := hRuniq r1 r2
      have hmem1 : (actT (-tr) a1, r2) ∈ ({z : T × R | ∃ t : ZMod p, z = (actT t a1, actR (-t) r1)} : Set (T × R)) :=
        ⟨-tr, by rw [neg_neg, htr]⟩
      have hw1 : ({z : T × R | ∃ t : ZMod p, z = (actT t a1, actR (-t) r1)} : Set (T × R)) =
          {z : T × R | ∃ t : ZMod p, z = (actT t (actT (-tr) a1), actR (-t) r2)} :=
        (orbit_eq hTadd hRadd hmem1).symm
      obtain ⟨s, hs, hsuniq⟩ := hTuniq (actT (-tr) a1) a2
      refine ⟨s, ?_, ?_⟩
      · dsimp only
        rw [hw1, shift_orbit hTadd s (actT (-tr) a1) r2, hs]
      · intro s' hs'
        rw [hw1, shift_orbit hTadd s' (actT (-tr) a1) r2] at hs'
        have hmem2 : (actT s' (actT (-tr) a1), r2) ∈ ({z : T × R | ∃ t : ZMod p, z = (actT t a2, actR (-t) r2)} : Set (T × R)) := by
          rw [← hs']
          exact mem_self hT0 hR0 (actT s' (actT (-tr) a1)) r2
        obtain ⟨t, ht⟩ := hmem2
        have h1 : actT s' (actT (-tr) a1) = actT t a2 := congrArg Prod.fst ht
        have h2 : actR (-t) r2 = r2 := (congrArg Prod.snd ht).symm
        obtain ⟨u0, _, hu0uniq⟩ := hRuniq r2 r2
        have hneg : -t = 0 := (hu0uniq (-t) h2).trans (hu0uniq 0 (hR0 r2)).symm
        have ht0 : t = 0 := by
          have := congrArg Neg.neg hneg
          rw [neg_neg, neg_zero] at this
          exact this
        rw [ht0, hT0] at h1
        exact hsuniq s' h1
  have hlift_intro : ∀ u a b r, step u a b →
      ∃ u0 b0 r0,
        (u0, r0) ∈ ({z : A × R | ∃ t : ZMod p, z = (actA t u, actR (-t) r)} : Set (A × R)) ∧
        step u0 a b0 ∧
        (b0, r0) ∈ ({z : B × R | ∃ t : ZMod p, z = (actB t b, actR (-t) r)} : Set (B × R)) := by
    intro u a b r hst
    exact ⟨u, b, r, mem_self hTA.2.1 hTR.2.1 u r, hst, mem_self hTB.2.1 hTR.2.1 b r⟩
  refine ⟨?_, hlift_intro, ?_, orbit_torsor actA hTA, orbit_torsor actB hTB⟩
  · rintro w ⟨u, r, rfl⟩ a
    obtain ⟨b, hb, hbuniq⟩ := hstep u a
    refine ⟨{z : B × R | ∃ t : ZMod p, z = (actB t b, actR (-t) r)}, ⟨⟨b, r, rfl⟩, hlift_intro u a b r hb⟩, ?_⟩
    rintro v ⟨⟨b1, r1, rfl⟩, ⟨u', b', r', hu', hst', hb'⟩⟩
    obtain ⟨t, ht⟩ := hu'
    have hu'eq : u' = actA t u := congrArg Prod.fst ht
    have hr'eq : r' = actR (-t) r := congrArg Prod.snd ht
    have hst_t : step u' a (actB t b) := by
      rw [hu'eq]
      exact (hEqA u a b t).mpr hb
    obtain ⟨b0, _, hb0uniq⟩ := hstep u' a
    have hb'eq : b' = actB t b := (hb0uniq b' hst').trans (hb0uniq (actB t b) hst_t).symm
    have hmem_out : (b', r') ∈ ({z : B × R | ∃ t : ZMod p, z = (actB t b, actR (-t) r)} : Set (B × R)) :=
      ⟨t, Prod.ext hb'eq hr'eq⟩
    exact (orbit_eq hTB.2.2.1 hTR.2.2.1 hb').symm.trans (orbit_eq hTB.2.2.1 hTR.2.2.1 hmem_out)
  · rintro w v a s ⟨u0, r0, rfl⟩ ⟨b0, r1, rfl⟩
    refine ⟨⟨actB s b0, r1, shift_orbit hTB.2.2.1 s b0 r1⟩,
      ⟨actA s u0, r0, shift_orbit hTA.2.2.1 s u0 r0⟩, ?_, ?_⟩
    · constructor
      · rintro ⟨u, b', r, hu, hst, ⟨⟨b, r'⟩, hv, heq⟩⟩
        have hb' : actB s b = b' := congrArg Prod.fst heq
        have hr' : r' = r := congrArg Prod.snd heq
        rw [hr'] at hv
        rw [← hb'] at hst
        exact ⟨u, b, r, hu, (hEqX u a b s).mp hst, hv⟩
      · rintro ⟨u, b, r, hu, hst, hv⟩
        exact ⟨u, actB s b, r, hu, (hEqX u a b s).mpr hst, ⟨(b, r), hv, rfl⟩⟩
    · constructor
      · rintro ⟨u', b', r, ⟨⟨u, ru⟩, hu, hequ⟩, hst, ⟨⟨b, rb⟩, hv, heqv⟩⟩
        have hu' : actA s u = u' := congrArg Prod.fst hequ
        have hru : ru = r := congrArg Prod.snd hequ
        have hb' : actB s b = b' := congrArg Prod.fst heqv
        have hrb : rb = r := congrArg Prod.snd heqv
        rw [hru] at hu
        rw [hrb] at hv
        rw [← hu', ← hb'] at hst
        exact ⟨u, b, r, hu, (hEqA u a b s).mp hst, hv⟩
      · rintro ⟨u, b, r, hu, hst, hv⟩
        exact ⟨actA s u, actB s b, r, ⟨(u, r), hu, rfl⟩, (hEqA u a b s).mpr hst, ⟨(b, r), hv, rfl⟩⟩
