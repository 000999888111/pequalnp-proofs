import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1792_aux

open Classical

private def mod3Fin (z : Int) : Fin 3 :=
  ⟨(z % 3).toNat, by
    have h1 : 0 ≤ z % 3 := Int.emod_nonneg z (by omega)
    have h2 : z % 3 < 3 := Int.emod_lt_of_pos z (by omega)
    omega⟩

private lemma mod3Fin_val (z : Int) : ((mod3Fin z).val : Int) = z % 3 := by
  dsimp [mod3Fin]
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

private lemma mod3Fin_eq_iff (z1 z2 : Int) : mod3Fin z1 = mod3Fin z2 ↔ z1 % 3 = z2 % 3 := by
  constructor
  · intro h
    have := congrArg (fun c : Fin 3 => (c.val : Int)) h
    rwa [mod3Fin_val, mod3Fin_val] at this
  · intro h
    apply Fin.ext
    dsimp [mod3Fin]
    rw [h]

private lemma mod3Fin_fin (c : Fin 3) : mod3Fin (c.val : Int) = c := by
  apply Fin.ext
  have hc : c.val < 3 := c.isLt
  dsimp [mod3Fin]
  have h1 : ((c.val : Int) % 3) = (c.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  exact Int.toNat_natCast c.val

private lemma mod3Fin_sub_mul3 (z q : Int) : mod3Fin (z - 3 * q) = mod3Fin z := by
  rw [mod3Fin_eq_iff]
  omega

private lemma mod3Fin_add_mul3 (z q : Int) : mod3Fin (z + 3 * q) = mod3Fin z := by
  rw [mod3Fin_eq_iff]
  omega

private def stepVal (a b : Fin 3) : Int :=
  if (a.val + 1) % 3 = b.val then 1 else -1

private lemma stepVal_cases (a b : Fin 3) (hab : a ≠ b) :
    (stepVal a b = 1 ∧ ((b.val : Int) - (a.val : Int)) % 3 = 1) ∨
    (stepVal a b = -1 ∧ ((b.val : Int) - (a.val : Int)) % 3 = 2) := by
  fin_cases a <;> fin_cases b <;> simp [stepVal] at hab ⊢

private lemma stepVal_diff_half (f1 f2 g1 g2 : Fin 3) (hf : f1 ≠ f2) (hg : g1 ≠ g2) :
    let d : Int := (stepVal f1 f2 - stepVal g1 g2) / 2
    2 * d = stepVal f1 f2 - stepVal g1 g2 ∧
    (stepVal g1 g2 = 1 → d = 0 ∨ d = -1) ∧
    (stepVal g1 g2 = -1 → d = 0 ∨ d = 1) ∧
    (((f2.val : Int) - (g2.val : Int) + d) % 3 = ((f1.val : Int) - (g1.val : Int)) % 3) := by
  fin_cases f1 <;> fin_cases f2 <;> fin_cases g1 <;> fin_cases g2 <;>
    simp [stepVal] at hf hg ⊢

private lemma mod3_add1_ne (c : Fin 3) :
    c ≠ mod3Fin ((c.val : Int) + 1) ∧ stepVal c (mod3Fin ((c.val : Int) + 1)) = 1 := by
  fin_cases c <;> decide

private lemma mod3_add2_ne (c : Fin 3) :
    c ≠ mod3Fin ((c.val : Int) + 2) ∧ stepVal c (mod3Fin ((c.val : Int) + 2)) = -1 := by
  fin_cases c <;> decide

private lemma mod3_step_from_h (g1 g2 : Fin 3) (hg : g1 ≠ g2) (h1 h2 : Int)
    (hstep1 : stepVal g1 g2 = 1 → h2 ≤ h1 ∧ h1 ≤ h2 + 1)
    (hstep2 : stepVal g1 g2 = -1 → h1 ≤ h2 ∧ h2 ≤ h1 + 1) :
    let f1 := mod3Fin ((g1.val : Int) - h1)
    let f2 := mod3Fin ((g2.val : Int) - h2)
    f1 ≠ f2 ∧ stepVal f1 f2 - stepVal g1 g2 = 2 * (h2 - h1) := by
  intro f1 f2
  have hcases := stepVal_cases g1 g2 hg
  rcases hcases with ⟨hs, hmod⟩ | ⟨hs, hmod⟩
  · have hb := hstep1 hs
    have hd : h2 - h1 = 0 ∨ h2 - h1 = -1 := by omega
    rcases hd with hd0 | hd1
    · have hf2_eq : f2 = mod3Fin ((f1.val : Int) + 1) := by
        dsimp only [f1, f2]; rw [mod3Fin_eq_iff, mod3Fin_val]; omega
      rw [hf2_eq]
      exact ⟨(mod3_add1_ne f1).1, by rw [(mod3_add1_ne f1).2, hs, hd0]; norm_num⟩
    · have hf2_eq : f2 = mod3Fin ((f1.val : Int) + 2) := by
        dsimp only [f1, f2]; rw [mod3Fin_eq_iff, mod3Fin_val]; omega
      rw [hf2_eq]
      exact ⟨(mod3_add2_ne f1).1, by rw [(mod3_add2_ne f1).2, hs, hd1]; norm_num⟩
  · have hb := hstep2 hs
    have hd : h2 - h1 = 0 ∨ h2 - h1 = 1 := by omega
    rcases hd with hd0 | hd1
    · have hf2_eq : f2 = mod3Fin ((f1.val : Int) + 2) := by
        dsimp only [f1, f2]; rw [mod3Fin_eq_iff, mod3Fin_val]; omega
      rw [hf2_eq]
      exact ⟨(mod3_add2_ne f1).1, by rw [(mod3_add2_ne f1).2, hs, hd0]; norm_num⟩
    · have hf2_eq : f2 = mod3Fin ((f1.val : Int) + 1) := by
        dsimp only [f1, f2]; rw [mod3Fin_eq_iff, mod3Fin_val]; omega
      rw [hf2_eq]
      exact ⟨(mod3_add1_ne f1).1, by rw [(mod3_add1_ne f1).2, hs, hd1]; norm_num⟩

private def hostAdj {n m : Nat} (src dst : Fin m → Fin (n + 1)) (u v : Fin (n + 1)) : Prop :=
  ∃ e : Fin m, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

private def hostConnected {n m : Nat} (src dst : Fin m → Fin (n + 1)) : Prop :=
  ∀ v : Fin (n + 1), Relation.ReflTransGen (hostAdj src dst) 0 v

private noncomputable def hostCirc {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (z : Fin m → Int) : Prop :=
  ∀ v : Fin (n + 1),
    (∑ e : Fin m, if src e = v then z e else 0) =
    (∑ e : Fin m, if dst e = v then z e else 0)

private def hostStep {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (f : Fin (n + 1) → Fin 3) (e : Fin m) : Int :=
  stepVal (f (src e)) (f (dst e))

private def hostGood {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (A : Fin (n + 1) → Fin 3 → Bool) (f : Fin (n + 1) → Fin 3) : Prop :=
  (∀ e : Fin m, f (src e) ≠ f (dst e)) ∧ ∀ v : Fin (n + 1), A v (f v) = true

private noncomputable def hostSame {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (f g : Fin (n + 1) → Fin 3) : Prop :=
  ∀ z : Fin m → Int, hostCirc src dst z →
    (∑ e : Fin m, z e * hostStep src dst f e) = ∑ e : Fin m, z e * hostStep src dst g e

private def ValidWalk {n m : Nat} (src dst : Fin m → Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) → List (Fin m × Bool) → Prop
  | u, v, [] => u = v
  | u, v, (e, true) :: rest => src e = u ∧ ValidWalk src dst (dst e) v rest
  | u, v, (e, false) :: rest => dst e = u ∧ ValidWalk src dst (src e) v rest

private noncomputable def walkFlow {m : Nat} : List (Fin m × Bool) → Fin m → Int
  | [], _ => 0
  | (e', b) :: rest, e => (if e' = e then (if b then 1 else -1) else 0) + walkFlow rest e

private lemma validWalk_append {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {u v w : Fin (n + 1)} {p q : List (Fin m × Bool)}
    (hp : ValidWalk src dst u v p) (hq : ValidWalk src dst v w q) :
    ValidWalk src dst u w (p ++ q) := by
  induction p generalizing u with
  | nil =>
      dsimp [ValidWalk] at hp
      subst hp
      exact hq
  | cons hd tl ih =>
      rcases hd with ⟨e, b⟩
      cases b
      · exact ⟨hp.1, ih hp.2⟩
      · exact ⟨hp.1, ih hp.2⟩

private lemma walkFlow_append {m : Nat} (p q : List (Fin m × Bool)) (e : Fin m) :
    walkFlow (p ++ q) e = walkFlow p e + walkFlow q e := by
  induction p with
  | nil => simp [walkFlow]
  | cons hd tl ih =>
      rcases hd with ⟨e', b⟩
      simp [walkFlow, ih, add_assoc]

private lemma walkFlow_div {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {u v : Fin (n + 1)} (p : List (Fin m × Bool)) (hp : ValidWalk src dst u v p)
    (x : Fin (n + 1)) :
    (∑ e : Fin m, if src e = x then walkFlow p e else 0) -
    (∑ e : Fin m, if dst e = x then walkFlow p e else 0) =
      (if u = x then (1 : Int) else 0) - (if v = x then 1 else 0) := by
  induction p generalizing u with
  | nil =>
      dsimp [ValidWalk] at hp
      subst hp
      simp [walkFlow]
  | cons hd tl ih =>
      rcases hd with ⟨e0, b⟩
      have hsrc : (∑ e : Fin m, if src e = x then walkFlow ((e0, b) :: tl) e else 0) =
          (if src e0 = x then (if b then (1 : Int) else -1) else 0) +
          (∑ e : Fin m, if src e = x then walkFlow tl e else 0) := by
        have h1 : ∀ e : Fin m,
            (if src e = x then walkFlow ((e0, b) :: tl) e else 0) =
            (if e = e0 then (if src e = x then (if b then (1 : Int) else -1) else 0) else 0) +
            (if src e = x then walkFlow tl e else 0) := by
          intro e
          dsimp [walkFlow]
          by_cases he : e = e0
          · subst he; by_cases hs : src e = x <;> simp [hs]
          · have he' : e0 ≠ e := Ne.symm he
            by_cases hs : src e = x <;> simp [he, he', hs]
        rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      have hdst : (∑ e : Fin m, if dst e = x then walkFlow ((e0, b) :: tl) e else 0) =
          (if dst e0 = x then (if b then (1 : Int) else -1) else 0) +
          (∑ e : Fin m, if dst e = x then walkFlow tl e else 0) := by
        have h1 : ∀ e : Fin m,
            (if dst e = x then walkFlow ((e0, b) :: tl) e else 0) =
            (if e = e0 then (if dst e = x then (if b then (1 : Int) else -1) else 0) else 0) +
            (if dst e = x then walkFlow tl e else 0) := by
          intro e
          dsimp [walkFlow]
          by_cases he : e = e0
          · subst he; by_cases hs : dst e = x <;> simp [hs]
          · have he' : e0 ≠ e := Ne.symm he
            by_cases hs : dst e = x <;> simp [he, he', hs]
        rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsrc, hdst]
      cases b
      · have htl := ih hp.2
        have hu : dst e0 = u := hp.1
        subst hu
        by_cases h1 : src e0 = x <;> by_cases h2 : dst e0 = x <;>
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at htl ⊢ <;> linarith
      · have htl := ih hp.2
        have hu : src e0 = u := hp.1
        subst hu
        by_cases h1 : src e0 = x <;> by_cases h2 : dst e0 = x <;>
          simp only [h1, h2, ↓reduceIte] at htl ⊢ <;> linarith

private lemma exists_walk_of_connected {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (hconn : hostConnected src dst) (v : Fin (n + 1)) :
    ∃ p : List (Fin m × Bool), ValidWalk src dst 0 v p := by
  have h := hconn v
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hadj ih =>
      rcases ih with ⟨p, hp⟩
      rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨p ++ [(e, true)], validWalk_append src dst hp ?_⟩
        exact ⟨h1, h2⟩
      · refine ⟨p ++ [(e, false)], validWalk_append src dst hp ?_⟩
        exact ⟨h2, h1⟩

private lemma potential_of_circ_zero {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (hconn : hostConnected src dst) (δ : Fin m → Int)
    (hδ : ∀ z : Fin m → Int, hostCirc src dst z → ∑ e : Fin m, z e * δ e = 0) :
    ∃ φ : Fin (n + 1) → Int, φ 0 = 0 ∧ ∀ e : Fin m, φ (dst e) - φ (src e) = δ e := by
  have hsame_walk : ∀ (v : Fin (n + 1)) (p1 p2 : List (Fin m × Bool)),
      ValidWalk src dst 0 v p1 → ValidWalk src dst 0 v p2 →
      (∑ e : Fin m, walkFlow p1 e * δ e) = ∑ e : Fin m, walkFlow p2 e * δ e := by
    intro v p1 p2 hp1 hp2
    let z : Fin m → Int := fun e => walkFlow p1 e - walkFlow p2 e
    have hz : hostCirc src dst z := by
      intro x
      have h1 := walkFlow_div src dst p1 hp1 x
      have h2 := walkFlow_div src dst p2 hp2 x
      have hs : (∑ e : Fin m, if src e = x then z e else 0) =
          (∑ e : Fin m, if src e = x then walkFlow p1 e else 0) -
          (∑ e : Fin m, if src e = x then walkFlow p2 e else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases h : src e = x <;> simp [z, h]
      have hd : (∑ e : Fin m, if dst e = x then z e else 0) =
          (∑ e : Fin m, if dst e = x then walkFlow p1 e else 0) -
          (∑ e : Fin m, if dst e = x then walkFlow p2 e else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases h : dst e = x <;> simp [z, h]
      linarith
    have h0 := hδ z hz
    have hsub : (∑ e : Fin m, z e * δ e) =
        (∑ e : Fin m, walkFlow p1 e * δ e) - (∑ e : Fin m, walkFlow p2 e * δ e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      dsimp [z]; ring
    linarith
  let wOf : Fin (n + 1) → List (Fin m × Bool) :=
    fun v => Classical.choose (exists_walk_of_connected src dst hconn v)
  have hwOf : ∀ v, ValidWalk src dst 0 v (wOf v) :=
    fun v => Classical.choose_spec (exists_walk_of_connected src dst hconn v)
  let φ : Fin (n + 1) → Int := fun v => ∑ e : Fin m, walkFlow (wOf v) e * δ e
  refine ⟨φ, ?_, ?_⟩
  · have h0 := hsame_walk 0 (wOf 0) [] (hwOf 0) rfl
    simpa [φ, walkFlow] using h0
  · intro e0
    have hw_ext : ValidWalk src dst 0 (dst e0) (wOf (src e0) ++ [(e0, true)]) :=
      validWalk_append src dst (hwOf (src e0)) ⟨rfl, rfl⟩
    have heq := hsame_walk (dst e0) (wOf (dst e0)) (wOf (src e0) ++ [(e0, true)]) (hwOf (dst e0)) hw_ext
    have hsum_ext : (∑ e : Fin m, walkFlow (wOf (src e0) ++ [(e0, true)]) e * δ e) =
        φ (src e0) + δ e0 := by
      have hterm : ∀ e : Fin m,
          walkFlow (wOf (src e0) ++ [(e0, true)]) e * δ e =
          walkFlow (wOf (src e0)) e * δ e + (if e = e0 then δ e else 0) := by
        intro e
        rw [walkFlow_append]
        dsimp [walkFlow]
        by_cases he : e = e0
        · subst he; simp; ring
        · have he' : e0 ≠ e := Ne.symm he
          simp [he, he']
      rw [Finset.sum_congr rfl (fun e _ => hterm e), Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [φ]
    change φ (dst e0) - φ (src e0) = δ e0
    dsimp only [φ] at heq ⊢
    rw [heq, hsum_ext]
    dsimp [φ]
    ring

private lemma circ_sum_potential_zero {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (φ : Fin (n + 1) → Int) (z : Fin m → Int) (hz : hostCirc src dst z) :
    ∑ e : Fin m, z e * (φ (dst e) - φ (src e)) = 0 := by
  have h1 : (∑ e : Fin m, z e * (φ (dst e) - φ (src e))) =
      (∑ e : Fin m, z e * φ (dst e)) - (∑ e : Fin m, z e * φ (src e)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => by ring)
  have hdst : (∑ e : Fin m, z e * φ (dst e)) =
      ∑ v : Fin (n + 1), φ v * (∑ e : Fin m, if dst e = v then z e else 0) := by
    have h2 : ∀ e : Fin m, z e * φ (dst e) =
        ∑ v : Fin (n + 1), if dst e = v then φ v * z e else 0 := by
      intro e
      rw [Finset.sum_ite_eq]
      simp [mul_comm]
    rw [Finset.sum_congr rfl (fun e _ => h2 e), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : dst e = v <;> simp [h]
  have hsrc : (∑ e : Fin m, z e * φ (src e)) =
      ∑ v : Fin (n + 1), φ v * (∑ e : Fin m, if src e = v then z e else 0) := by
    have h2 : ∀ e : Fin m, z e * φ (src e) =
        ∑ v : Fin (n + 1), if src e = v then φ v * z e else 0 := by
      intro e
      rw [Finset.sum_ite_eq]
      simp [mul_comm]
    rw [Finset.sum_congr rfl (fun e _ => h2 e), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : src e = v <;> simp [h]
  rw [h1, hdst, hsrc]
  have heq : (∑ v : Fin (n + 1), φ v * (∑ e : Fin m, if dst e = v then z e else 0)) =
      ∑ v : Fin (n + 1), φ v * (∑ e : Fin m, if src e = v then z e else 0) :=
    Finset.sum_congr rfl (fun v _ => by rw [hz v])
  linarith

private def ValidH {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (A : Fin (n + 1) → Fin 3 → Bool) (g : Fin (n + 1) → Fin 3)
    (h : Fin (n + 1) → Int) : Prop :=
  (∀ e : Fin m,
    (hostStep src dst g e = 1 → h (dst e) ≤ h (src e) ∧ h (src e) ≤ h (dst e) + 1) ∧
    (hostStep src dst g e = -1 → h (src e) ≤ h (dst e) ∧ h (dst e) ≤ h (src e) + 1)) ∧
  (∀ v : Fin (n + 1), A v (mod3Fin ((g v).val - h v)) = true)

private lemma validH_iff_coloring {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (A : Fin (n + 1) → Fin 3 → Bool) (hconn : hostConnected src dst)
    (g : Fin (n + 1) → Fin 3) (hg : hostGood src dst A g)
    (f : Fin (n + 1) → Fin 3) :
    (hostGood src dst A f ∧ hostSame src dst f g) ↔
    ∃ h : Fin (n + 1) → Int, ValidH src dst A g h ∧
      ∀ v : Fin (n + 1), f v = mod3Fin ((g v).val - h v) := by
  constructor
  · rintro ⟨hf, hsame⟩
    let δ : Fin m → Int := fun e => (hostStep src dst f e - hostStep src dst g e) / 2
    have h2δ : ∀ e : Fin m, 2 * δ e = hostStep src dst f e - hostStep src dst g e := by
      intro e
      exact (stepVal_diff_half (f (src e)) (f (dst e)) (g (src e)) (g (dst e)) (hf.1 e) (hg.1 e)).1
    have hcirc0 : ∀ z : Fin m → Int, hostCirc src dst z → ∑ e : Fin m, z e * δ e = 0 := by
      intro z hz
      have hsum := hsame z hz
      have h2 : 2 * (∑ e : Fin m, z e * δ e) = 0 := by
        rw [Finset.mul_sum]
        have ht : ∀ e : Fin m, 2 * (z e * δ e) =
            z e * hostStep src dst f e - z e * hostStep src dst g e := by
          intro e
          calc 2 * (z e * δ e) = z e * (2 * δ e) := by ring
            _ = z e * (hostStep src dst f e - hostStep src dst g e) := by rw [h2δ e]
            _ = z e * hostStep src dst f e - z e * hostStep src dst g e := by ring
        rw [Finset.sum_congr rfl (fun e _ => ht e), Finset.sum_sub_distrib, hsum, sub_self]
      omega
    rcases potential_of_circ_zero src dst hconn δ hcirc0 with ⟨φ, hφ0, hφ_edge⟩
    let c0 : Int := ((g 0).val - (f 0).val) % 3
    let h : Fin (n + 1) → Int := fun v => φ v + c0
    have hdiff : ∀ e : Fin m, h (dst e) - h (src e) = δ e := by
      intro e; dsimp [h]; linarith [hφ_edge e]
    have hmod_inv : ∀ v : Fin (n + 1),
        ((f v).val - (g v).val + h v) % 3 = 0 := by
      intro v
      have hreach := hconn v
      induction hreach with
      | refl =>
          dsimp [h, c0]
          rw [hφ0]
          omega
      | @tail u w _ hadj ih =>
          rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · subst h1; subst h2
            have hm := (stepVal_diff_half (f (src e)) (f (dst e)) (g (src e)) (g (dst e))
              (hf.1 e) (hg.1 e)).2.2.2
            have hd : h (dst e) - h (src e) =
                (stepVal (f (src e)) (f (dst e)) - stepVal (g (src e)) (g (dst e))) / 2 :=
              hdiff e
            omega
          · subst h1; subst h2
            have hm := (stepVal_diff_half (f (src e)) (f (dst e)) (g (src e)) (g (dst e))
              (hf.1 e) (hg.1 e)).2.2.2
            have hd : h (dst e) - h (src e) =
                (stepVal (f (src e)) (f (dst e)) - stepVal (g (src e)) (g (dst e))) / 2 :=
              hdiff e
            omega
    have hf_eq : ∀ v : Fin (n + 1), f v = mod3Fin ((g v).val - h v) := by
      intro v
      have hm := hmod_inv v
      rw [← mod3Fin_fin (f v), mod3Fin_eq_iff]
      omega
    refine ⟨h, ⟨?_, ?_⟩, hf_eq⟩
    · intro e
      have hs := stepVal_diff_half (f (src e)) (f (dst e)) (g (src e)) (g (dst e)) (hf.1 e) (hg.1 e)
      have hd : h (dst e) - h (src e) =
          (stepVal (f (src e)) (f (dst e)) - stepVal (g (src e)) (g (dst e))) / 2 := hdiff e
      constructor
      · intro h1
        have h1' : stepVal (g (src e)) (g (dst e)) = 1 := h1
        have := hs.2.1 h1'
        omega
      · intro h1
        have h1' : stepVal (g (src e)) (g (dst e)) = -1 := h1
        have := hs.2.2.1 h1'
        omega
    · intro v
      rw [← hf_eq v]
      exact hf.2 v
  · rintro ⟨h, ⟨hEdge, hA⟩, hf_eq⟩
    have hf_edge : ∀ e : Fin m, f (src e) ≠ f (dst e) ∧
        hostStep src dst f e - hostStep src dst g e = 2 * (h (dst e) - h (src e)) := by
      intro e
      have hres := mod3_step_from_h (g (src e)) (g (dst e)) (hg.1 e) (h (src e)) (h (dst e))
        (hEdge e).1 (hEdge e).2
      dsimp only [hostStep]
      rw [hf_eq (src e), hf_eq (dst e)]
      exact hres
    refine ⟨⟨fun e => (hf_edge e).1, fun v => by rw [hf_eq v]; exact hA v⟩, ?_⟩
    intro z hz
    have h0 := circ_sum_potential_zero src dst h z hz
    have hsub : (∑ e : Fin m, z e * hostStep src dst f e) -
        (∑ e : Fin m, z e * hostStep src dst g e) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have ht : ∀ e : Fin m,
          z e * hostStep src dst f e - z e * hostStep src dst g e =
          2 * (z e * (h (dst e) - h (src e))) := by
        intro e
        calc z e * hostStep src dst f e - z e * hostStep src dst g e
            = z e * (hostStep src dst f e - hostStep src dst g e) := by ring
          _ = z e * (2 * (h (dst e) - h (src e))) := by rw [(hf_edge e).2]
          _ = 2 * (z e * (h (dst e) - h (src e))) := by ring
      rw [Finset.sum_congr rfl (fun e _ => ht e), ← Finset.mul_sum, h0, mul_zero]
    linarith

private abbrev Rec (k : Nat) :=
  Bool × (Fin k → Fin 3) × (Fin k → Fin k → Fin 3 → Fin (3 * k + 4))

private lemma card_Rec (k : Nat) :
    Fintype.card (Rec k) = 2 * 3 ^ k * (3 * k + 4) ^ (3 * k * k) := by
  simp only [Rec, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul]
  have hexp : 3 * (k * k) = 3 * k * k := by ring
  rw [hexp]
  ring

private noncomputable def decodeRec (k : Nat) (r : Rec k) : Finset (Fin k → Bool) :=
  if r.1 = false then ∅
  else
    let gPort := r.2.1
    let M := r.2.2
    Finset.univ.filter (fun x : Fin k → Bool =>
      ∃ y : Fin k → Fin (3 * k),
        (∀ i : Fin k, mod3Fin ((gPort i).val - (y i).val) = if x i then 1 else 0) ∧
        (∀ i j : Fin k,
          ((M i j ⟨(y i).val % 3, Nat.mod_lt _ (by omega)⟩).val : Int) - 3 * (k : Int) ≤
          ((y j).val : Int) - 3 * (((y i).val / 3 : Nat) : Int)))

private lemma class_in_decodeRec {k n m : Nat}
    (src dst : Fin m → Fin (n + 1)) (port : Fin k → Fin (n + 1))
    (A : Fin (n + 1) → Fin 3 → Bool) (hconn : hostConnected src dst)
    (g : Fin (n + 1) → Fin 3) (hg : hostGood src dst A g)
    (T : Finset (Fin k → Bool))
    (hT : T = Finset.univ.filter (fun x : Fin k → Bool =>
      ∃ f : Fin (n + 1) → Fin 3, hostGood src dst A f ∧ hostSame src dst f g ∧
        ∀ i : Fin k, f (port i) = if x i then 1 else 0))
    (hT_ne : T.Nonempty) :
    ∃ r : Rec k, decodeRec k r = T := by
  by_cases hk0 : k = 0
  · subst hk0
    let M0 : Fin 0 → Fin 0 → Fin 3 → Fin 4 := fun i => Fin.elim0 i
    refine ⟨(true, fun i => Fin.elim0 i, M0), ?_⟩
    ext x
    have hx_eq : ∀ y : Fin 0 → Bool, y = x := fun y => funext (fun i => Fin.elim0 i)
    rcases hT_ne with ⟨x0, hx0⟩
    have hxT : x ∈ T := hx_eq x0 ▸ hx0
    simp only [decodeRec, Bool.true_eq_false, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and, hxT, iff_true]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hk1 : 1 ≤ k := by omega
    have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
    let L : (Fin k → Int) → Prop := fun y =>
      ∃ h : Fin (n + 1) → Int, ValidH src dst A g h ∧ ∀ i : Fin k, h (port i) = y i
    have hL_zero : L (fun _ => 0) := by
      refine ⟨fun _ => 0, ⟨?_, ?_⟩, fun _ => rfl⟩
      · intro e; dsimp only; constructor <;> intro _ <;> omega
      · intro v; dsimp only; simp only [sub_zero, mod3Fin_fin]; exact hg.2 v
    have hL_shift : ∀ (y : Fin k → Int) (c : Int), L y → L (fun i => y i + 3 * c) := by
      rintro y c ⟨h, ⟨hE, hA⟩, hy⟩
      refine ⟨fun v => h v + 3 * c, ⟨?_, ?_⟩, fun i => by dsimp only; rw [hy i]⟩
      · intro e
        dsimp only
        constructor
        · intro h1; have := (hE e).1 h1; omega
        · intro h1; have := (hE e).2 h1; omega
      · intro v
        dsimp only
        have heq : (g v).val - (h v + 3 * c) = ((g v).val - h v) - 3 * c := by ring
        rw [heq, mod3Fin_sub_mul3]
        exact hA v
    have hL_min : ∀ y1 y2 : Fin k → Int, L y1 → L y2 → L (fun i => min (y1 i) (y2 i)) := by
      rintro y1 y2 ⟨h1, ⟨hE1, hA1⟩, hy1⟩ ⟨h2, ⟨hE2, hA2⟩, hy2⟩
      refine ⟨fun v => min (h1 v) (h2 v), ⟨?_, ?_⟩, fun i => by dsimp only; rw [hy1 i, hy2 i]⟩
      · intro e
        dsimp only
        constructor
        · intro hs; have a1 := (hE1 e).1 hs; have a2 := (hE2 e).1 hs; omega
        · intro hs; have a1 := (hE1 e).2 hs; have a2 := (hE2 e).2 hs; omega
      · intro v
        dsimp only
        rcases min_choice (h1 v) (h2 v) with hm | hm <;> rw [hm]
        · exact hA1 v
        · exact hA2 v
    have hL_max : ∀ y1 y2 : Fin k → Int, L y1 → L y2 → L (fun i => max (y1 i) (y2 i)) := by
      rintro y1 y2 ⟨h1, ⟨hE1, hA1⟩, hy1⟩ ⟨h2, ⟨hE2, hA2⟩, hy2⟩
      refine ⟨fun v => max (h1 v) (h2 v), ⟨?_, ?_⟩, fun i => by dsimp only; rw [hy1 i, hy2 i]⟩
      · intro e
        dsimp only
        constructor
        · intro hs; have a1 := (hE1 e).1 hs; have a2 := (hE2 e).1 hs; omega
        · intro hs; have a1 := (hE1 e).2 hs; have a2 := (hE2 e).2 hs; omega
      · intro v
        dsimp only
        rcases max_choice (h1 v) (h2 v) with hm | hm <;> rw [hm]
        · exact hA1 v
        · exact hA2 v
    have hL_inf' : ∀ (S : Finset (Fin k)) (hS : S.Nonempty) (F : Fin k → Fin k → Int),
        (∀ a ∈ S, L (F a)) → L (fun i => S.inf' hS (fun a => F a i)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
      | @insert a T haT ih =>
          intro hne F hF
          by_cases hTne : T.Nonempty
          · have h1 : (fun i => (insert a T).inf' hne (fun b => F b i)) =
                fun i => min (F a i) (T.inf' hTne (fun b => F b i)) := by
              funext i
              exact Finset.inf'_insert hTne (f := fun b => F b i)
            rw [h1]
            exact hL_min _ _ (hF a (Finset.mem_insert_self a T))
              (ih hTne F (fun b hb => hF b (Finset.mem_insert_of_mem hb)))
          · rw [Finset.not_nonempty_iff_eq_empty] at hTne
            subst hTne
            have h1 : (fun i => (insert a (∅ : Finset (Fin k))).inf' hne (fun b => F b i)) = F a := by
              funext i
              exact Finset.inf'_singleton (b := a) (f := fun b => F b i)
            rw [h1]
            exact hF a (Finset.mem_singleton_self a)
    have hL_sup' : ∀ (S : Finset (Fin k)) (hS : S.Nonempty) (F : Fin k → Fin k → Int),
        (∀ a ∈ S, L (F a)) → L (fun i => S.sup' hS (fun a => F a i)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
      | @insert a T haT ih =>
          intro hne F hF
          by_cases hTne : T.Nonempty
          · have h1 : (fun i => (insert a T).sup' hne (fun b => F b i)) =
                fun i => max (F a i) (T.sup' hTne (fun b => F b i)) := by
              funext i
              exact Finset.sup'_insert hTne (f := fun b => F b i)
            rw [h1]
            exact hL_max _ _ (hF a (Finset.mem_insert_self a T))
              (ih hTne F (fun b hb => hF b (Finset.mem_insert_of_mem hb)))
          · rw [Finset.not_nonempty_iff_eq_empty] at hTne
            subst hTne
            have h1 : (fun i => (insert a (∅ : Finset (Fin k))).sup' hne (fun b => F b i)) = F a := by
              funext i
              exact Finset.sup'_singleton (b := a) (f := fun b => F b i)
            rw [h1]
            exact hF a (Finset.mem_singleton_self a)
    have hL_pair_char : ∀ y : Fin k → Int,
        L y ↔ ∀ i j : Fin k, ∃ w : Fin k → Int, L w ∧ y i ≤ w i ∧ w j ≤ y j := by
      intro y
      constructor
      · intro hy i j; exact ⟨y, hy, le_refl _, le_refl _⟩
      · intro hpair
        let w : Fin k → Fin k → Fin k → Int := fun i j => Classical.choose (hpair i j)
        have hw : ∀ i j, L (w i j) ∧ y i ≤ w i j i ∧ w i j j ≤ y j :=
          fun i j => Classical.choose_spec (hpair i j)
        let a : Fin k → Fin k → Int := fun i t => Finset.univ.inf' hne_k (fun j => w i j t)
        have haL : ∀ i, L (a i) := fun i => hL_inf' Finset.univ hne_k (w i) (fun j _ => (hw i j).1)
        let z : Fin k → Int := fun t => Finset.univ.sup' hne_k (fun i => a i t)
        have hzL : L z := hL_sup' Finset.univ hne_k a (fun i _ => haL i)
        have hzy : z = y := by
          funext j
          apply le_antisymm
          · refine Finset.sup'_le _ _ ?_
            intro i _
            exact le_trans (Finset.inf'_le (fun j' => w i j' j) (Finset.mem_univ j)) (hw i j).2.2
          · refine le_trans ?_ (Finset.le_sup' (fun i => a i j) (Finset.mem_univ j))
            refine Finset.le_inf' _ _ ?_
            intro j' _
            exact (hw j j').2.1
        rwa [← hzy]
    have hL_compress : ∀ y : Fin k → Int, L y →
        ∃ y' : Fin k → Int, L y' ∧ (∀ i : Fin k, 0 ≤ y' i ∧ y' i < 3 * (k : Int)) ∧
          (∀ i : Fin k, y' i % 3 = y i % 3) := by
      intro y hy
      let m0 : Int := Finset.univ.inf' hne_k y
      let y0 : Fin k → Int := fun i => y i + 3 * (-(m0 / 3))
      have hy0L : L y0 := hL_shift y (-(m0 / 3)) hy
      have hy0_nn : ∀ i : Fin k, 0 ≤ y0 i := by
        intro i
        have hmi : m0 ≤ y i := Finset.inf'_le y (Finset.mem_univ i)
        dsimp [y0]
        omega
      have hy0_mod : ∀ i : Fin k, y0 i % 3 = y i % 3 := by
        intro i; dsimp [y0]; omega
      suffices hdesc : ∀ s : Nat, ∀ z : Fin k → Int,
          L z → (∀ i, 0 ≤ z i) → (∑ i : Fin k, (z i).toNat) = s →
          ∃ y' : Fin k → Int, L y' ∧ (∀ i : Fin k, 0 ≤ y' i ∧ y' i < 3 * (k : Int)) ∧
            (∀ i : Fin k, y' i % 3 = z i % 3) by
        rcases hdesc (∑ i : Fin k, (y0 i).toNat) y0 hy0L hy0_nn rfl with ⟨y', hy'L, hy'b, hy'm⟩
        exact ⟨y', hy'L, hy'b, fun i => (hy'm i).trans (hy0_mod i)⟩
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
          intro z hzL hznn hsum
          by_cases hlt : ∀ i : Fin k, z i < 3 * (k : Int)
          · exact ⟨z, hzL, fun i => ⟨hznn i, hlt i⟩, fun _ => rfl⟩
          · push Not at hlt
            rcases hlt with ⟨i1, hi1⟩
            let blk : Fin k → Nat := fun i => (z i).toNat / 3
            let Hit : Finset Nat := (Finset.univ.erase i1).image blk
            have hHit_lt : Hit.card < (Finset.range k).card := by
              calc Hit.card ≤ (Finset.univ.erase i1).card := Finset.card_image_le
                _ = k - 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin]
                _ < k := by omega
                _ = (Finset.range k).card := by simp
            have hex_t : ∃ t ∈ Finset.range k, t ∉ Hit := by
              by_contra hno
              push Not at hno
              have hsub : Finset.range k ⊆ Hit := fun t ht => hno t ht
              have := Finset.card_le_card hsub
              omega
            rcases hex_t with ⟨t, ht_rng, ht_nhit⟩
            rw [Finset.mem_range] at ht_rng
            have hblk_ne : ∀ i : Fin k, blk i ≠ t := by
              intro i
              by_cases hi : i = i1
              · subst hi; dsimp [blk]; omega
              · intro heq
                apply ht_nhit
                exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, heq⟩
            let B : Int := 3 * (t : Int)
            have hgap : ∀ i : Fin k, z i < B ∨ B + 3 ≤ z i := by
              intro i
              have hne := hblk_ne i
              have hnn := hznn i
              dsimp [blk] at hne
              dsimp [B]
              omega
            let cB : Fin k → Int := fun _ => B
            have hcBL : L cB := by
              have h := hL_shift (fun _ => 0) (t : Int) hL_zero
              simpa [cB, B] using h
            let zSh : Fin k → Int := fun i => z i + 3 * (-1 : Int)
            have hzShL : L zSh := hL_shift z (-1) hzL
            let z1 : Fin k → Int := fun i => min (z i) (max (cB i) (zSh i))
            have hz1L : L z1 := hL_min z _ hzL (hL_max cB zSh hcBL hzShL)
            have hz1_eq : ∀ i : Fin k, z1 i = if z i < B then z i else z i - 3 := by
              intro i
              rcases hgap i with hl | hr
              · have : ¬ B + 3 ≤ z i := by omega
                dsimp [z1, cB, zSh]
                simp only [hl, ↓reduceIte]
                omega
              · have hnl : ¬ z i < B := by omega
                dsimp [z1, cB, zSh]
                simp only [hnl, ↓reduceIte]
                omega
            have hz1_nn : ∀ i : Fin k, 0 ≤ z1 i := by
              intro i
              rw [hz1_eq i]
              rcases hgap i with hl | hr
              · simp [hl, hznn i]
              · have hnl : ¬ z i < B := by omega
                simp only [hnl, ↓reduceIte]
                dsimp [B] at hr; omega
            have hz1_mod : ∀ i : Fin k, z1 i % 3 = z i % 3 := by
              intro i; rw [hz1_eq i]; split_ifs <;> omega
            have hz1_le : ∀ i : Fin k, (z1 i).toNat ≤ (z i).toNat := by
              intro i; rw [hz1_eq i]; split_ifs <;> omega
            have hz1_lt_i1 : (z1 i1).toNat < (z i1).toNat := by
              rw [hz1_eq i1]
              have hnl : ¬ z i1 < B := by dsimp [B]; omega
              simp only [hnl, ↓reduceIte]
              omega
            have hsum_lt : (∑ i : Fin k, (z1 i).toNat) < s := by
              rw [← hsum]
              exact Finset.sum_lt_sum (fun i _ => hz1_le i) ⟨i1, Finset.mem_univ i1, hz1_lt_i1⟩
            rcases ih (∑ i : Fin k, (z1 i).toNat) hsum_lt z1 hz1L hz1_nn rfl with
              ⟨y', hy'L, hy'b, hy'm⟩
            exact ⟨y', hy'L, hy'b, fun i => (hy'm i).trans (hz1_mod i)⟩
    let hasLe : Fin k → Fin k → Fin 3 → Int → Prop := fun i j r t =>
      ∃ w : Fin k → Int, L w ∧ (r.val : Int) ≤ w i ∧ w j ≤ t
    have hhasLe_3 : ∀ (i j : Fin k) (r : Fin 3), hasLe i j r 3 := by
      intro i j r
      refine ⟨fun _ => 3, ?_, by dsimp only; have := r.isLt; omega, le_refl _⟩
      have h := hL_shift (fun _ => 0) 1 hL_zero
      simpa using h
    let Mval : Fin k → Fin k → Fin 3 → Nat := fun i j r =>
      sInf {a : Nat | hasLe i j r ((a : Int) - 3 * (k : Int))}
    have hMval_lt : ∀ i j r, Mval i j r < 3 * k + 4 := by
      intro i j r
      have hmem : 3 * k + 3 ∈ {a : Nat | hasLe i j r ((a : Int) - 3 * (k : Int))} := by
        simp only [Set.mem_ofPred_eq]
        have heq : ((3 * k + 3 : Nat) : Int) - 3 * (k : Int) = 3 := by push_cast; ring
        rw [heq]
        exact hhasLe_3 i j r
      have hle : Mval i j r ≤ 3 * k + 3 := Nat.sInf_le hmem
      omega
    have hMval_iff : ∀ (i j : Fin k) (r : Fin 3) (t : Int),
        -(3 * (k : Int)) ≤ t →
        (hasLe i j r t ↔ ((Mval i j r : Int) - 3 * (k : Int) ≤ t)) := by
      intro i j r t ht
      have hne : {a : Nat | hasLe i j r ((a : Int) - 3 * (k : Int))}.Nonempty := by
        refine ⟨3 * k + 3, ?_⟩
        simp only [Set.mem_ofPred_eq]
        have heq : ((3 * k + 3 : Nat) : Int) - 3 * (k : Int) = 3 := by push_cast; ring
        rw [heq]
        exact hhasLe_3 i j r
      constructor
      · intro h
        let a : Nat := (t + 3 * (k : Int)).toNat
        have ha : ((a : Int) - 3 * (k : Int)) = t := by
          dsimp [a]; omega
        have hmem : a ∈ {a : Nat | hasLe i j r ((a : Int) - 3 * (k : Int))} := by
          simp only [Set.mem_ofPred_eq, ha]; exact h
        have hle : Mval i j r ≤ a := Nat.sInf_le hmem
        omega
      · intro hle
        have hmem : hasLe i j r ((Mval i j r : Int) - 3 * (k : Int)) := Nat.sInf_mem hne
        rcases hmem with ⟨w, hwL, hwi, hwj⟩
        exact ⟨w, hwL, hwi, le_trans hwj hle⟩
    let M : Fin k → Fin k → Fin 3 → Fin (3 * k + 4) :=
      fun i j r => ⟨Mval i j r, hMval_lt i j r⟩
    refine ⟨(true, fun i => g (port i), M), ?_⟩
    ext x
    rw [hT]
    simp only [decodeRec, Bool.true_eq_false, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨y, hy_mod, hy_M⟩
      let yZ : Fin k → Int := fun i => ((y i).val : Int)
      have hyZ_L : L yZ := by
        rw [hL_pair_char]
        intro i j
        let qi : Int := (((y i).val / 3 : Nat) : Int)
        let ri : Fin 3 := ⟨(y i).val % 3, Nat.mod_lt _ (by omega)⟩
        have hti : -(3 * (k : Int)) ≤ yZ j - 3 * qi := by
          dsimp [yZ, qi]
          have := (y i).isLt
          omega
        have hhas : hasLe i j ri (yZ j - 3 * qi) := (hMval_iff i j ri (yZ j - 3 * qi) hti).mpr (hy_M i j)
        rcases hhas with ⟨w, hwL, hwi, hwj⟩
        refine ⟨fun t => w t + 3 * qi, hL_shift w qi hwL, ?_, ?_⟩
        · dsimp [yZ, qi, ri] at hwi ⊢
          have := Nat.div_add_mod (y i).val 3
          omega
        · dsimp [yZ, qi] at hwj ⊢
          omega
      rcases hyZ_L with ⟨h, hValid, hhport⟩
      let f : Fin (n + 1) → Fin 3 := fun v => mod3Fin ((g v).val - h v)
      have hfg : hostGood src dst A f ∧ hostSame src dst f g :=
        (validH_iff_coloring src dst A hconn g hg f).mpr ⟨h, hValid, fun _ => rfl⟩
      refine ⟨f, hfg.1, hfg.2, ?_⟩
      intro i
      dsimp only [f]
      rw [hhport i]
      exact hy_mod i
    · rintro ⟨f, hf, hsame, hfport⟩
      rcases (validH_iff_coloring src dst A hconn g hg f).mp ⟨hf, hsame⟩ with ⟨h, hValid, hfeq⟩
      have hy0L : L (fun i => h (port i)) := ⟨h, hValid, fun _ => rfl⟩
      rcases hL_compress (fun i => h (port i)) hy0L with ⟨y', hy'L, hy'b, hy'm⟩
      let y : Fin k → Fin (3 * k) := fun i =>
        ⟨(y' i).toNat, by have := hy'b i; omega⟩
      have hy_val : ∀ i : Fin k, ((y i).val : Int) = y' i := by
        intro i
        dsimp [y]
        exact Int.toNat_of_nonneg (hy'b i).1
      refine ⟨y, ?_, ?_⟩
      · intro i
        rw [hy_val i, ← hfport i, hfeq (port i), mod3Fin_eq_iff]
        have := hy'm i
        omega
      · intro i j
        let qi : Int := (((y i).val / 3 : Nat) : Int)
        let ri : Fin 3 := ⟨(y i).val % 3, Nat.mod_lt _ (by omega)⟩
        have hti : -(3 * (k : Int)) ≤ ((y j).val : Int) - 3 * qi := by
          dsimp [qi]; have := (y i).isLt; omega
        rw [← hMval_iff i j ri (((y j).val : Int) - 3 * qi) hti]
        refine ⟨fun t => y' t + 3 * (-qi), hL_shift y' (-qi) hy'L, ?_, ?_⟩
        · dsimp only
          rw [← hy_val i]
          dsimp [qi, ri]
          have := Nat.div_add_mod (y i).val 3
          omega
        · dsimp only
          rw [← hy_val j]
          dsimp [qi]
          omega

private inductive GVert (k : Nat) (Forb : Finset (Fin k → Bool)) : Type
  | port : Fin k → GVert k Forb
  | neg : Fin k → GVert k Forb
  | connP : Fin k → GVert k Forb
  | chain : {w : Fin k → Bool // w ∈ Forb} → Fin (k + 1) → GVert k Forb
  | mid : {w : Fin k → Bool // w ∈ Forb} → Fin k → GVert k Forb
  deriving DecidableEq

private def gVertEquivSum (k : Nat) (Forb : Finset (Fin k → Bool)) :
    GVert k Forb ≃
      (((Fin k ⊕ Fin k) ⊕ Fin k) ⊕ ({w : Fin k → Bool // w ∈ Forb} × Fin (k + 1))) ⊕
        ({w : Fin k → Bool // w ∈ Forb} × Fin k) where
  toFun
    | .port i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))
    | .neg i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
    | .connP i => Sum.inl (Sum.inl (Sum.inr i))
    | .chain w t => Sum.inl (Sum.inr (w, t))
    | .mid w i => Sum.inr (w, i)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => .port i
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => .neg i
    | Sum.inl (Sum.inl (Sum.inr i)) => .connP i
    | Sum.inl (Sum.inr (w, t)) => .chain w t
    | Sum.inr (w, i) => .mid w i
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (((i | i) | i) | ⟨w, t⟩) | ⟨w, i⟩ <;> rfl

private instance gVertFintype (k : Nat) (Forb : Finset (Fin k → Bool)) :
    Fintype (GVert k Forb) :=
  Fintype.ofEquiv _ (gVertEquivSum k Forb).symm

private inductive GEdge (k : Nat) (Forb : Finset (Fin k → Bool)) : Type
  | eRootConn : Fin k → GEdge k Forb
  | eConnPort : Fin k → GEdge k Forb
  | ePortNeg : Fin k → GEdge k Forb
  | eMidLeft : {w : Fin k → Bool // w ∈ Forb} → Fin k → GEdge k Forb
  | eMidRight : {w : Fin k → Bool // w ∈ Forb} → Fin k → GEdge k Forb
  | eMidLit : {w : Fin k → Bool // w ∈ Forb} → Fin k → GEdge k Forb
  deriving DecidableEq

private def gEdgeEquivSum (k : Nat) (Forb : Finset (Fin k → Bool)) :
    GEdge k Forb ≃
      ((((Fin k ⊕ Fin k) ⊕ Fin k) ⊕ ({w : Fin k → Bool // w ∈ Forb} × Fin k)) ⊕
        ({w : Fin k → Bool // w ∈ Forb} × Fin k)) ⊕
        ({w : Fin k → Bool // w ∈ Forb} × Fin k) where
  toFun
    | .eRootConn i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
    | .eConnPort i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
    | .ePortNeg i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
    | .eMidLeft w i => Sum.inl (Sum.inl (Sum.inr (w, i)))
    | .eMidRight w i => Sum.inl (Sum.inr (w, i))
    | .eMidLit w i => Sum.inr (w, i)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) => .eRootConn i
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) => .eConnPort i
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => .ePortNeg i
    | Sum.inl (Sum.inl (Sum.inr (w, i))) => .eMidLeft w i
    | Sum.inl (Sum.inr (w, i)) => .eMidRight w i
    | Sum.inr (w, i) => .eMidLit w i
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with ((((i | i) | i) | ⟨w, i⟩) | ⟨w, i⟩) | ⟨w, i⟩ <;> rfl

private instance gEdgeFintype (k : Nat) (Forb : Finset (Fin k → Bool)) :
    Fintype (GEdge k Forb) :=
  Fintype.ofEquiv _ (gEdgeEquivSum k Forb).symm

private def gSrc {k : Nat} {Forb : Finset (Fin k → Bool)} :
    GEdge k Forb → Option (GVert k Forb)
  | .eRootConn _ => none
  | .eConnPort i => some (.connP i)
  | .ePortNeg i => some (.port i)
  | .eMidLeft w i => some (.mid w i)
  | .eMidRight w i => some (.mid w i)
  | .eMidLit w i => some (.mid w i)

private def gDst {k : Nat} {Forb : Finset (Fin k → Bool)} :
    GEdge k Forb → Option (GVert k Forb)
  | .eRootConn i => some (.connP i)
  | .eConnPort i => some (.port i)
  | .ePortNeg i => some (.neg i)
  | .eMidLeft w i => some (.chain w ⟨i.val, by omega⟩)
  | .eMidRight w i => some (.chain w ⟨i.val + 1, by omega⟩)
  | .eMidLit w i => some (if w.1 i then .port i else .neg i)

private def gPal {k : Nat} {Forb : Finset (Fin k → Bool)} :
    Option (GVert k Forb) → Fin 3 → Bool
  | none => fun _ => true
  | some (.port _) => fun c => decide (c ≠ 2)
  | some (.neg _) => fun c => decide (c ≠ 2)
  | some (.connP _) => fun _ => true
  | some (.chain _ t) =>
      if t.val = 0 then fun c => decide (c = 2)
      else if t.val = k then fun c => decide (c = 0)
      else fun c => decide (c ≠ 1)
  | some (.mid _ _) => fun _ => true

private lemma realize_rel (k : Nat) (R : Finset (Fin k → Bool)) :
    ∃ (n m : Nat) (src dst : Fin m → Fin (n + 1)) (port : Fin k → Fin (n + 1))
      (A : Fin (n + 1) → Fin 3 → Bool),
      hostConnected src dst ∧
      ∀ x : Fin k → Bool,
        (∃ f : Fin (n + 1) → Fin 3, hostGood src dst A f ∧
          ∀ i : Fin k, f (port i) = if x i then 1 else 0) ↔ x ∈ R := by
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hR : R.Nonempty
    · refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ => true, ?_, ?_⟩
      · intro v; have hv : v = 0 := Fin.ext (by omega); subst hv; exact Relation.ReflTransGen.refl
      · intro x
        rcases hR with ⟨x0, hx0⟩
        have hxeq : x0 = x := funext (fun i => Fin.elim0 i)
        have hxR : x ∈ R := hxeq ▸ hx0
        simp only [hxR, iff_true]
        exact ⟨fun _ => 0, ⟨fun e => Fin.elim0 e, fun _ => rfl⟩, fun i => Fin.elim0 i⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      subst hR
      refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ => false, ?_, ?_⟩
      · intro v; have hv : v = 0 := Fin.ext (by omega); subst hv; exact Relation.ReflTransGen.refl
      · intro x
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨f, ⟨_, hA⟩, _⟩
        have := hA 0
        simp at this
  · have hk1 : 1 ≤ k := by omega
    let Forb : Finset (Fin k → Bool) := Finset.univ \ R
    let n := Fintype.card (GVert k Forb)
    let m := Fintype.card (GEdge k Forb)
    let eV0 : GVert k Forb ≃ Fin n := Fintype.equivFin (GVert k Forb)
    let eV : Option (GVert k Forb) ≃ Fin (n + 1) :=
      { toFun := fun o =>
          match o with
          | none => 0
          | some v => ⟨(eV0 v).val + 1, by omega⟩
        invFun := fun i =>
          if h : i.val = 0 then none
          else some (eV0.symm ⟨i.val - 1, by omega⟩)
        left_inv := fun o => by
          cases o with
          | none => simp
          | some v =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
              congr 1
              have h1 : (⟨(eV0 v).val + 1 - 1, by omega⟩ : Fin n) = eV0 v := by
                apply Fin.ext; exact Nat.add_sub_cancel _ 1
              rw [h1, Equiv.symm_apply_apply]
        right_inv := fun i => by
          by_cases h : i.val = 0
          · simp only [h, ↓reduceDIte]
            apply Fin.ext; exact h.symm
          · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
            apply Fin.ext; dsimp; omega }
    let eE : Fin m ≃ GEdge k Forb := (Fintype.equivFin (GEdge k Forb)).symm
    let src : Fin m → Fin (n + 1) := fun e => eV (gSrc (eE e))
    let dst : Fin m → Fin (n + 1) := fun e => eV (gDst (eE e))
    let port : Fin k → Fin (n + 1) := fun i => eV (some (.port i))
    let A : Fin (n + 1) → Fin 3 → Bool := fun v c => gPal (eV.symm v) c
    have hadj_of_edge : ∀ ge : GEdge k Forb,
        hostAdj src dst (eV (gSrc ge)) (eV (gDst ge)) ∧
        hostAdj src dst (eV (gDst ge)) (eV (gSrc ge)) := by
      intro ge
      refine ⟨⟨eE.symm ge, Or.inl ⟨by simp [src], by simp [dst]⟩⟩,
              ⟨eE.symm ge, Or.inr ⟨by simp [src], by simp [dst]⟩⟩⟩
    have hconn : hostConnected src dst := by
      intro v
      have hv : v = eV (eV.symm v) := (eV.apply_symm_apply v).symm
      rw [hv]
      have hroot : (0 : Fin (n + 1)) = eV none := rfl
      rw [hroot]
      have hreach_connP : ∀ i : Fin k,
          Relation.ReflTransGen (hostAdj src dst) (eV none) (eV (some (.connP i))) := fun i =>
        Relation.ReflTransGen.single (hadj_of_edge (.eRootConn i)).1
      have hreach_port : ∀ i : Fin k,
          Relation.ReflTransGen (hostAdj src dst) (eV none) (eV (some (.port i))) := fun i =>
        Relation.ReflTransGen.tail (hreach_connP i) (hadj_of_edge (.eConnPort i)).1
      have hreach_neg : ∀ i : Fin k,
          Relation.ReflTransGen (hostAdj src dst) (eV none) (eV (some (.neg i))) := fun i =>
        Relation.ReflTransGen.tail (hreach_port i) (hadj_of_edge (.ePortNeg i)).1
      have hreach_mid : ∀ w (i : Fin k),
          Relation.ReflTransGen (hostAdj src dst) (eV none) (eV (some (.mid w i))) := by
        intro w i
        cases hw : w.1 i
        · have h1 := (hadj_of_edge (.eMidLit w i)).2
          dsimp [gSrc, gDst] at h1
          rw [hw] at h1
          exact Relation.ReflTransGen.tail (hreach_neg i) h1
        · have h1 := (hadj_of_edge (.eMidLit w i)).2
          dsimp [gSrc, gDst] at h1
          rw [hw] at h1
          exact Relation.ReflTransGen.tail (hreach_port i) h1
      cases eV.symm v with
      | none => exact Relation.ReflTransGen.refl
      | some gv =>
          cases gv with
          | connP i => exact hreach_connP i
          | port i => exact hreach_port i
          | neg i => exact hreach_neg i
          | mid w i => exact hreach_mid w i
          | chain w t =>
              by_cases ht : t.val < k
              · have h1 := (hadj_of_edge (.eMidLeft w ⟨t.val, ht⟩)).1
                dsimp [gSrc, gDst] at h1
                exact Relation.ReflTransGen.tail (hreach_mid w ⟨t.val, ht⟩) h1
              · have htk : t.val = k := by omega
                let i0 : Fin k := ⟨k - 1, by omega⟩
                have h1 := (hadj_of_edge (.eMidRight w i0)).1
                dsimp [gSrc, gDst] at h1
                have ht_eq : (⟨i0.val + 1, by omega⟩ : Fin (k + 1)) = t := by
                  apply Fin.ext; dsimp [i0]; omega
                rw [ht_eq] at h1
                exact Relation.ReflTransGen.tail (hreach_mid w i0) h1
    refine ⟨n, m, src, dst, port, A, hconn, ?_⟩
    intro x
    constructor
    · rintro ⟨f, ⟨hf_edge, hf_A⟩, hf_port⟩
      by_contra hxR
      have hxF : x ∈ Forb := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxR⟩
      let w : {w : Fin k → Bool // w ∈ Forb} := ⟨x, hxF⟩
      have hge_ne : ∀ ge : GEdge k Forb, f (eV (gSrc ge)) ≠ f (eV (gDst ge)) := by
        intro ge
        have h1 := hf_edge (eE.symm ge)
        simpa [src, dst] using h1
      have hpal : ∀ o : Option (GVert k Forb), gPal o (f (eV o)) = true := by
        intro o
        have h1 := hf_A (eV o)
        simpa [A] using h1
      have hlit_one : ∀ i : Fin k, f (eV (some (if x i then .port i else .neg i))) = 1 := by
        intro i
        have hp := hf_port i
        dsimp [port] at hp
        cases hx : x i
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          have hne := hge_ne (.ePortNeg i)
          dsimp [gSrc, gDst] at hne
          have hpn := hpal (some (.neg i))
          dsimp [gPal] at hpn
          rw [hp] at hne
          generalize hfn : f (eV (some (.neg i))) = c at hne hpn ⊢
          fin_cases c <;> simp at hne hpn ⊢
        · simp only [hx, ↓reduceIte] at hp ⊢
          exact hp
      have hchain2 : ∀ t : Nat, (ht : t ≤ k) → f (eV (some (.chain w ⟨t, by omega⟩))) = 2 := by
        intro t
        induction t with
        | zero =>
            intro _
            have h0 := hpal (some (.chain w ⟨0, by omega⟩))
            dsimp [gPal] at h0
            simpa using h0
        | succ t ih =>
            intro ht
            have hprev := ih (by omega)
            let ti : Fin k := ⟨t, by omega⟩
            have hleft := hge_ne (.eMidLeft w ti)
            have hright := hge_ne (.eMidRight w ti)
            have hlit := hge_ne (.eMidLit w ti)
            dsimp [gSrc, gDst] at hleft hright hlit
            rw [hprev] at hleft
            rw [hlit_one ti] at hlit
            have hpt := hpal (some (.chain w ⟨t + 1, by omega⟩))
            dsimp [gPal] at hpt
            have hne0 : f (eV (some (.chain w ⟨t + 1, by omega⟩))) ≠ 0 := by
              intro hzero
              rw [hzero] at hright
              generalize hm : f (eV (some (.mid w ti))) = cm at hleft hright hlit
              fin_cases cm <;> simp at hleft hright hlit
            split_ifs at hpt with htk
            · exact absurd (of_decide_eq_true hpt) hne0
            · have hne1 : f (eV (some (.chain w ⟨t + 1, by omega⟩))) ≠ 1 := of_decide_eq_true hpt
              generalize hfc : f (eV (some (.chain w ⟨t + 1, by omega⟩))) = cc at hne0 hne1 ⊢
              fin_cases cc <;> simp at hne0 hne1 ⊢
      have hk_val := hchain2 k (le_refl k)
      have hpk := hpal (some (.chain w ⟨k, by omega⟩))
      dsimp [gPal] at hpk
      have hkn0 : k ≠ 0 := by omega
      simp only [hkn0, ↓reduceIte, decide_eq_true_eq] at hpk
      rw [hk_val] at hpk
      exact absurd hpk (by decide)
    · intro hxR
      have hdiff : ∀ w : {w : Fin k → Bool // w ∈ Forb}, ∃ i0 : Fin k, x i0 ≠ w.1 i0 := by
        intro w
        by_contra hall
        push Not at hall
        have heq : x = w.1 := funext hall
        have hwR : w.1 ∉ R := (Finset.mem_sdiff.mp w.2).2
        exact hwR (heq ▸ hxR)
      let iWit : {w : Fin k → Bool // w ∈ Forb} → Fin k := fun w => Classical.choose (hdiff w)
      have hiWit : ∀ w, x (iWit w) ≠ w.1 (iWit w) := fun w => Classical.choose_spec (hdiff w)
      let fOpt : Option (GVert k Forb) → Fin 3
        | none => 0
        | some (.port i) => if x i then 1 else 0
        | some (.neg i) => if x i then 0 else 1
        | some (.connP _) => 2
        | some (.chain w t) => if t.val ≤ (iWit w).val then 2 else 0
        | some (.mid w i) =>
            if i.val < (iWit w).val then
              if (if w.1 i then (if x i then (1 : Fin 3) else 0) else (if x i then 0 else 1)) = 0
              then 1 else 0
            else if i.val = (iWit w).val then 1
            else 2
      let f : Fin (n + 1) → Fin 3 := fun v => fOpt (eV.symm v)
      refine ⟨f, ⟨?_, ?_⟩, ?_⟩
      · intro e
        dsimp only [f, src, dst]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        cases ge : eE e with
        | eRootConn i =>
            dsimp [gSrc, gDst, fOpt]; decide
        | eConnPort i =>
            dsimp [gSrc, gDst, fOpt]
            cases x i <;> decide
        | ePortNeg i =>
            dsimp [gSrc, gDst, fOpt]
            cases x i <;> decide
        | eMidLeft w i =>
            dsimp [gSrc, gDst, fOpt]
            split_ifs <;> omega
        | eMidRight w i =>
            dsimp [gSrc, gDst, fOpt]
            split_ifs <;> omega
        | eMidLit w i =>
            dsimp [gSrc, gDst]
            have hlit_val : fOpt (some (if w.1 i then .port i else .neg i)) =
                if w.1 i then (if x i then (1 : Fin 3) else 0) else (if x i then 0 else 1) := by
              cases w.1 i <;> rfl
            rw [hlit_val]
            dsimp [fOpt]
            by_cases hlt : i.val < (iWit w).val
            · simp only [hlt, ↓reduceIte]
              cases w.1 i <;> cases x i <;> decide
            · by_cases heq : i.val = (iWit w).val
              · simp only [heq, lt_irrefl, ↓reduceIte]
                have hne : x i ≠ w.1 i := by
                  have hieq : i = iWit w := Fin.ext heq
                  rw [hieq]; exact hiWit w
                cases hw : w.1 i <;> cases hx : x i <;> simp [hw, hx] at hne ⊢
              · simp only [hlt, heq, ↓reduceIte]
                cases w.1 i <;> cases x i <;> decide
      · intro v
        dsimp only [A, f]
        cases eV.symm v with
        | none => rfl
        | some gv =>
            cases gv with
            | port i => dsimp [gPal, fOpt]; cases x i <;> decide
            | neg i => dsimp [gPal, fOpt]; cases x i <;> decide
            | connP i => rfl
            | mid w i => rfl
            | chain w t =>
                dsimp [gPal, fOpt]
                have hiLt : (iWit w).val < k := (iWit w).isLt
                split_ifs <;> first | omega | decide
      · intro i
        dsimp only [f, port]
        rw [Equiv.symm_apply_apply]

private noncomputable def hostFam {k n m : Nat}
    (src dst : Fin m → Fin (n + 1)) (port : Fin k → Fin (n + 1))
    (A : Fin (n + 1) → Fin 3 → Bool) : Finset (Finset (Fin k → Bool)) :=
  ((Finset.univ.filter (hostGood src dst A)).image (fun g =>
    Finset.univ.filter (fun x : Fin k → Bool =>
      ∃ f : Fin (n + 1) → Fin 3, hostGood src dst A f ∧ hostSame src dst f g ∧
        ∀ i : Fin k, f (port i) = if x i then 1 else 0))).filter (fun T => T.Nonempty)

private lemma hostFam_biUnion {k n m : Nat}
    (src dst : Fin m → Fin (n + 1)) (port : Fin k → Fin (n + 1))
    (A : Fin (n + 1) → Fin 3 → Bool) (x : Fin k → Bool) :
    x ∈ (hostFam src dst port A).biUnion id ↔
      ∃ f : Fin (n + 1) → Fin 3, hostGood src dst A f ∧
        ∀ i : Fin k, f (port i) = if x i then 1 else 0 := by
  simp only [hostFam, Finset.mem_biUnion, id_eq, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨T, ⟨⟨g, _, rfl⟩, _⟩, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨f, hf, _, hfp⟩
    exact ⟨f, hf, hfp⟩
  · rintro ⟨f, hf, hfp⟩
    let Tf : Finset (Fin k → Bool) := Finset.univ.filter (fun x' : Fin k → Bool =>
      ∃ f' : Fin (n + 1) → Fin 3, hostGood src dst A f' ∧ hostSame src dst f' f ∧
        ∀ i : Fin k, f' (port i) = if x' i then 1 else 0)
    have hxTf : x ∈ Tf := by
      simp only [Tf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f, hf, fun _ _ => rfl, hfp⟩
    exact ⟨Tf, ⟨⟨f, hf, rfl⟩, ⟨x, hxTf⟩⟩, hxTf⟩

theorem main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ k h : Nat,
      let D := 2*3^k*(3*k+4)^(3*k*k)
      D^h < 2^(2^k) →
      let X := Fin k → Bool
      let outcomes := fun (n m : Nat) (src dst : Fin m → Fin (n+1))
          (port : Fin k → Fin (n+1)) (A : Fin (n+1) → Fin 3 → Bool) =>
        let V := Fin (n+1)
        let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
        let connected := ∀ v : V, Relation.ReflTransGen adj 0 v
        let circ := fun (z : Fin m → Int) => ∀ v : V,
          (∑ e : Fin m, if src e = v then z e else 0) = (∑ e : Fin m, if dst e = v then z e else 0)
        let step := fun (f : V → Fin 3) (e : Fin m) =>
          if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
        let good := fun (f : V → Fin 3) => (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ v, A v (f v) = true
        let same := fun (f g : V → Fin 3) => ∀ z, circ z →
          (∑ e : Fin m, z e * step f e) = ∑ e : Fin m, z e * step g e
        let fam := (Finset.univ.filter good).image (fun g => Finset.univ.filter (fun x : X =>
          ∃ f : V → Fin 3, good f ∧ same f g ∧ ∀ i, f (port i) = if x i then 1 else 0))
        (connected, fam.filter (fun T => T.Nonempty))
      ∃ R : Finset X,
        (∃ (n m : Nat) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1))
            (A : Fin (n+1) → Fin 3 → Bool),
          let H := outcomes n m src dst port A
          H.1 ∧ H.2.biUnion id = R) ∧
        ∀ (n m : Nat) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1))
            (A : Fin (n+1) → Fin 3 → Bool),
          let H := outcomes n m src dst port A
          H.1 → H.2.biUnion id = R → h < H.2.card := by
  intro k h D hDh X outcomes
  have hout_eq : ∀ (n m : Nat) (src dst : Fin m → Fin (n + 1))
      (port : Fin k → Fin (n + 1)) (A : Fin (n + 1) → Fin 3 → Bool),
      ((outcomes n m src dst port A).1 ↔ hostConnected src dst) ∧
      (outcomes n m src dst port A).2 = hostFam src dst port A := by
    intro n m src dst port A
    have hcirc_iff : ∀ z : Fin m → Int,
        (∀ v : Fin (n + 1),
          (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (z e) 0) =
          (∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (z e) 0)) ↔
        hostCirc src dst z := by
      intro z
      refine forall_congr' (fun v => ?_)
      have h1 : (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (z e) 0) =
          ∑ e : Fin m, if src e = v then z e else 0 :=
        Finset.sum_congr rfl (fun e _ => by by_cases h : src e = v <;> simp [h])
      have h2 : (∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (z e) 0) =
          ∑ e : Fin m, if dst e = v then z e else 0 :=
        Finset.sum_congr rfl (fun e _ => by by_cases h : dst e = v <;> simp [h])
      rw [h1, h2]
    have hstep_eq : ∀ (f : Fin (n + 1) → Fin 3) (e : Fin m),
        @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) 1 (-1) =
        hostStep src dst f e := by
      intro f e
      dsimp [hostStep, stepVal]
      by_cases h : ((f (src e)).val + 1) % 3 = (f (dst e)).val <;> simp [h]
    have hsame_iff : ∀ f g : Fin (n + 1) → Fin 3,
        (∀ z : Fin m → Int,
          (∀ v : Fin (n + 1),
            (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (z e) 0) =
            (∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (z e) 0)) →
          (∑ e : Fin m, z e * @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val)
              (Classical.propDecidable _) 1 (-1)) =
          (∑ e : Fin m, z e * @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val)
              (Classical.propDecidable _) 1 (-1))) ↔
        hostSame src dst f g := by
      intro f g
      refine forall_congr' (fun z => imp_congr (hcirc_iff z) ?_)
      have h1 : (∑ e : Fin m, z e * @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val)
            (Classical.propDecidable _) 1 (-1)) = ∑ e : Fin m, z e * hostStep src dst f e :=
        Finset.sum_congr rfl (fun e _ => by rw [hstep_eq])
      have h2 : (∑ e : Fin m, z e * @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val)
            (Classical.propDecidable _) 1 (-1)) = ∑ e : Fin m, z e * hostStep src dst g e :=
        Finset.sum_congr rfl (fun e _ => by rw [hstep_eq])
      rw [h1, h2]
    refine ⟨Iff.rfl, ?_⟩
    ext T
    dsimp only [outcomes, hostFam]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine and_congr ?_ Iff.rfl
    refine exists_congr (fun g => and_congr Iff.rfl ?_)
    refine iff_of_eq (congrArg (· = T) ?_)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine exists_congr (fun f => and_congr Iff.rfl (and_congr (hsame_iff f g)
      (forall_congr' (fun i => by cases x i <;> simp))))
  let decodeTuple : (Fin h → Rec k) → Finset (Fin k → Bool) :=
    fun tup => Finset.univ.biUnion (fun t : Fin h => decodeRec k (tup t))
  let Img : Finset (Finset (Fin k → Bool)) := Finset.univ.image decodeTuple
  have hImg_lt : Img.card < (Finset.univ : Finset (Finset (Fin k → Bool))).card := by
    have hcard_dom : (Finset.univ : Finset (Fin h → Rec k)).card = D ^ h := by
      rw [Finset.card_univ, Fintype.card_fun, card_Rec, Fintype.card_fin]
    have hcard_cod : (Finset.univ : Finset (Finset (Fin k → Bool))).card = 2 ^ (2 ^ k) := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc Img.card ≤ (Finset.univ : Finset (Fin h → Rec k)).card := Finset.card_image_le
      _ = D ^ h := hcard_dom
      _ < 2 ^ (2 ^ k) := hDh
      _ = (Finset.univ : Finset (Finset (Fin k → Bool))).card := hcard_cod.symm
  have hex_R : ∃ R : Finset (Fin k → Bool), R ∉ Img := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Finset (Fin k → Bool))) ⊆ Img := fun R _ => hall R
    have := Finset.card_le_card hsub
    omega
  rcases hex_R with ⟨R, hR_notImg⟩
  refine ⟨R, ?_, ?_⟩
  · rcases realize_rel k R with ⟨n, m, src, dst, port, A, hconn, hrel⟩
    refine ⟨n, m, src, dst, port, A, ?_, ?_⟩
    · exact (hout_eq n m src dst port A).1.mpr hconn
    · rw [(hout_eq n m src dst port A).2]
      ext x
      have h1 : x ∈ @Finset.biUnion _ _ (fun a b => Classical.propDecidable (a = b))
          (hostFam src dst port A) id ↔ ∃ T ∈ hostFam src dst port A, x ∈ T := by
        simp only [Finset.mem_biUnion, id_eq]
      have h2 : (∃ T ∈ hostFam src dst port A, x ∈ T) ↔ x ∈ (hostFam src dst port A).biUnion id := by
        simp only [Finset.mem_biUnion, id_eq]
      exact h1.trans (h2.trans ((hostFam_biUnion src dst port A x).trans (hrel x)))
  · intro n m src dst port A H hconn0 hbiU0
    dsimp only [H] at hconn0 hbiU0 ⊢
    have hconn : hostConnected src dst := (hout_eq n m src dst port A).1.mp hconn0
    have hfam_eq : (outcomes n m src dst port A).2 = hostFam src dst port A :=
      (hout_eq n m src dst port A).2
    rw [hfam_eq] at hbiU0 ⊢
    by_contra hle
    have hcard_le : (hostFam src dst port A).card ≤ h := by omega
    let eF : Fin (hostFam src dst port A).card ≃ {T // T ∈ hostFam src dst port A} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (hostFam src dst port A))).symm
    have hrec_each : ∀ T ∈ hostFam src dst port A, ∃ r : Rec k, decodeRec k r = T := by
      intro T hT
      simp only [hostFam, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hT
      rcases hT with ⟨⟨g, hg, hTeq⟩, hTne⟩
      exact class_in_decodeRec src dst port A hconn g hg T hTeq.symm hTne
    let emptyRec : Rec k := (false, fun _ => 0, fun _ _ _ => 0)
    have hemptyRec : decodeRec k emptyRec = ∅ := by simp [decodeRec, emptyRec]
    let tup : Fin h → Rec k := fun t =>
      if ht : t.val < (hostFam src dst port A).card then
        let T := eF ⟨t.val, ht⟩
        Classical.choose (hrec_each T.1 T.2)
      else emptyRec
    have htup_eq : decodeTuple tup = R := by
      rw [← hbiU0]
      ext x
      simp only [decodeTuple, Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
      constructor
      · rintro ⟨t, ht⟩
        by_cases hlt : t.val < (hostFam src dst port A).card
        · dsimp only [tup] at ht
          simp only [hlt, ↓reduceDIte] at ht
          have hspec := Classical.choose_spec (hrec_each (eF ⟨t.val, hlt⟩).1 (eF ⟨t.val, hlt⟩).2)
          rw [hspec] at ht
          exact ⟨(eF ⟨t.val, hlt⟩).1, (eF ⟨t.val, hlt⟩).2, ht⟩
        · dsimp only [tup] at ht
          simp only [hlt, ↓reduceDIte, hemptyRec, Finset.notMem_empty] at ht
      · rintro ⟨T, hT, hxT⟩
        let idx := eF.symm ⟨T, hT⟩
        let t : Fin h := ⟨idx.val, lt_of_lt_of_le idx.isLt hcard_le⟩
        refine ⟨t, ?_⟩
        dsimp only [tup]
        have hlt : t.val < (hostFam src dst port A).card := idx.isLt
        simp only [hlt, ↓reduceDIte]
        have hidx_eq : (⟨t.val, hlt⟩ : Fin (hostFam src dst port A).card) = idx := rfl
        rw [hidx_eq]
        have heF_eq : eF idx = ⟨T, hT⟩ := eF.apply_symm_apply ⟨T, hT⟩
        have hspec := Classical.choose_spec (hrec_each (eF idx).1 (eF idx).2)
        rw [hspec, heF_eq]
        exact hxT
    exact hR_notImg (Finset.mem_image.mpr ⟨tup, Finset.mem_univ _, htup_eq⟩)

end PEqualNP.Outside.L_lib_1792_aux

theorem PEqualNP.Outside.L_lib_1792 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k h : Nat,
  let D := 2*3^k*(3*k+4)^(3*k*k)
  D^h < 2^(2^k) →
  let X := Fin k → Bool
  let outcomes := fun (n m : Nat) (src dst : Fin m → Fin (n+1))
      (port : Fin k → Fin (n+1)) (A : Fin (n+1) → Fin 3 → Bool) =>
    let V := Fin (n+1)
    let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
    let connected := ∀ v : V, Relation.ReflTransGen adj 0 v
    let circ := fun (z : Fin m → Int) => ∀ v : V,
      (∑ e : Fin m, if src e = v then z e else 0) = (∑ e : Fin m, if dst e = v then z e else 0)
    let step := fun (f : V → Fin 3) (e : Fin m) =>
      if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
    let good := fun (f : V → Fin 3) => (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ v, A v (f v) = true
    let same := fun (f g : V → Fin 3) => ∀ z, circ z →
      (∑ e : Fin m, z e * step f e) = ∑ e : Fin m, z e * step g e
    let fam := (Finset.univ.filter good).image (fun g => Finset.univ.filter (fun x : X =>
      ∃ f : V → Fin 3, good f ∧ same f g ∧ ∀ i, f (port i) = if x i then 1 else 0))
    (connected, fam.filter (fun T => T.Nonempty))
  ∃ R : Finset X,
    (∃ (n m : Nat) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1))
        (A : Fin (n+1) → Fin 3 → Bool),
      let H := outcomes n m src dst port A
      H.1 ∧ H.2.biUnion id = R) ∧
    ∀ (n m : Nat) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1))
        (A : Fin (n+1) → Fin 3 → Bool),
      let H := outcomes n m src dst port A
      H.1 → H.2.biUnion id = R → h < H.2.card := by
  exact PEqualNP.Outside.L_lib_1792_aux.main
