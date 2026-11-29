import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2938_aux

open BigOperators Submodule

abbrev Colour := Fin 3
abbrev Word (k : Nat) := Fin k → Colour
abbrev Coeff := ZMod 2
abbrev WF (k : Nat) := Word k → Coeff
abbrev Index (k : Nat) := Option (Fin k × Fin 2)

def coord {k : Nat} (p : Index k) (x : Word k) : Coeff :=
  p.elim 1 (fun t => if (x t.1).val = t.2.val then 1 else 0)

def pairCoord {k : Nat} (p : Index k × Index k) (x : Word k) : Coeff :=
  coord p.1 x * coord p.2 x

def space (k : Nat) : Submodule Coeff (WF k) := span Coeff (Set.range (@pairCoord k))

def oneHot {k : Nat} (i : Fin k) (c : Colour) (x : Word k) : Coeff :=
  if x i = c then 1 else 0

def coefficient (c : Colour) : Option (Fin 2) → Coeff
  | none => if c = 2 then 1 else 0
  | some d => if c.val = d.val ∨ c = 2 then 1 else 0

def idx {k : Nat} (i : Fin k) (a : Option (Fin 2)) : Index k :=
  a.map fun c => (i, c)

theorem oneHotSum {k : Nat} (i : Fin k) (c : Colour) (x : Word k) :
    oneHot i c x = ∑ a : Option (Fin 2), coefficient c a * coord (idx i a) x := by
  rw [Fintype.sum_option, Fin.sum_univ_two]
  have closed : ∀ a c : Colour,
      (if a = c then 1 else 0 : Coeff) = coefficient c none * 1 +
        (coefficient c (some 0) * (if a.val = 0 then 1 else 0) +
          coefficient c (some 1) * (if a.val = 1 then 1 else 0)) := by decide
  exact closed (x i) c

theorem productMem {k : Nat} (i j : Fin k) (a b : Colour) :
    (fun x => oneHot i a x * oneHot j b x) ∈ space k := by
  have expand :
      (fun x => oneHot i a x * oneHot j b x) =
        ∑ e : Option (Fin 2), ∑ f : Option (Fin 2),
          (coefficient a e * coefficient b f) • pairCoord (idx i e, idx j f) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pairCoord]
    rw [oneHotSum i, oneHotSum j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    ring
  rw [expand]
  apply (space k).sum_mem
  intro e _
  apply (space k).sum_mem
  intro f _
  exact (space k).smul_mem _ (subset_span (Set.mem_range_self _))

def equalColour {k : Nat} (i j : Fin k) (a b : Colour ≃ Colour) (x : Word k) : Coeff :=
  if a (x i) = b (x j) then 1 else 0

theorem equalSum {k : Nat} (i j : Fin k) (a b : Colour ≃ Colour) (x : Word k) :
    equalColour i j a b x = ∑ c : Colour, oneHot i (a.symm c) x * oneHot j (b.symm c) x := by
  simp only [equalColour, oneHot, Equiv.eq_symm_apply]
  generalize ha : a (x i) = u
  generalize hb : b (x j) = v
  fin_cases u <;> fin_cases v <;> decide +revert

theorem equalMem {k : Nat} (i j : Fin k) (a b : Colour ≃ Colour) :
    equalColour i j a b ∈ space k := by
  have he : equalColour i j a b =
      ∑ c : Colour, fun x => oneHot i (a.symm c) x * oneHot j (b.symm c) x := by
    funext x
    simpa only [Finset.sum_apply] using equalSum i j a b x
  rw [he]
  exact (space k).sum_mem (fun c _ => productMem i j (a.symm c) (b.symm c))

def rainbow (a b c : Colour) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def rainbowValue (a b c : Colour) : Coeff :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0

theorem rainbowParity (a b c : Colour) :
    rainbowValue a b c = 1 + (if a = b then 1 else 0) +
      (if a = c then 1 else 0) + (if b = c then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def transport {k : Nat} (i j l : Fin k) (a b c : Colour ≃ Colour) (x : Word k) : Coeff :=
  rainbowValue (a (x i)) (b (x j)) (c (x l))

theorem transportMem {k : Nat} (i j l : Fin k) (a b c : Colour ≃ Colour) :
    transport i j l a b c ∈ space k := by
  have he : transport i j l a b c =
      pairCoord (none, none) + equalColour i j a b + equalColour i l a c +
        equalColour j l b c := by
    funext x
    exact rainbowParity _ _ _
  rw [he]
  exact (space k).add_mem ((space k).add_mem ((space k).add_mem
    (subset_span (Set.mem_range_self _)) (equalMem i j a b)) (equalMem i l a c)) (equalMem j l b c)

theorem sparseTests {k : Nat} {T : Type} [Fintype T] (R : Finset T) (test : T → WF k)
    (hs : ∀ i ∈ R, test i ∈ space k) :
    ∃ S : Finset T, S ⊆ R ∧ S.card ≤ (2*k+1)^2 ∧
      ∀ x : Word k, (∃ i ∈ S, test i x ≠ 0) ↔ ∃ i ∈ R, test i x ≠ 0 := by
  classical
  have hEmpty : LinearIndepOn Coeff test (∅ : Set T) := linearIndependent_empty_type
  obtain ⟨s, hsR, _, hspan, hind⟩ := exists_linearIndepOn_extension hEmpty
    (show (∅ : Set T) ⊆ (R : Set T) from Set.empty_subset _)
  let S : Finset T := s.toFinset
  have hS : (S : Set T) = s := Set.coe_toFinset _
  have hsub : S ⊆ R := by exact_mod_cast (hS ▸ hsR)
  have hd : Module.finrank Coeff (space k) ≤ (2*k+1)^2 := by
    refine (finrank_range_le_card (@pairCoord k)).trans ?_
    simp [Index, Fintype.card_prod, pow_two, Nat.mul_comm]
  have hr : span Coeff (Set.range (test ∘ (@Subtype.val T (· ∈ s)))) ≤ space k := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hs i.val (hsR i.property)
  have hCard : S.card ≤ (2*k+1)^2 := by
    rw [show S.card = Fintype.card s by simp [S]]
    have hei : LinearIndependent Coeff (test ∘ (@Subtype.val T (· ∈ s))) := hind
    rw [← finrank_span_eq_card hei]
    exact (Submodule.finrank_mono hr).trans hd
  refine ⟨S, hsub, hCard, fun x => ⟨fun ⟨i, hi, hn⟩ => ⟨i, hsub hi, hn⟩, ?_⟩⟩
  intro ⟨i, hi, hn⟩
  by_contra h
  have hk : span Coeff (test '' s) ≤ LinearMap.ker (LinearMap.proj x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change test j x = 0
    by_contra hz
    exact h ⟨j, by exact_mod_cast (hS.symm ▸ hj), hz⟩
  exact hn (hk (hspan ⟨i, hi, rfl⟩))

theorem rainbowSurj (a b c t : Colour) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    t = a ∨ t = b ∨ t = c := by
  have closed : ∀ a b c t : Colour, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
  exact closed a b c t ab ac bc

theorem starTriples {I : Type*} [DecidableEq I] (N : Finset I) (a : I → Colour)
    (allowed : I → Prop) :
    (∀ c : Colour, ∃ i ∈ N, allowed i ∧ a i = c) ↔
    ∃ i ∈ N, ∃ j ∈ N, ∃ l ∈ N, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      allowed i ∧ allowed j ∧ allowed l ∧ a i ≠ a j ∧ a i ≠ a l ∧ a j ≠ a l := by
  constructor
  · intro h
    obtain ⟨i, hi, fi, ai⟩ := h 0
    obtain ⟨j, hj, fj, aj⟩ := h 1
    obtain ⟨l, hl, fl, al⟩ := h 2
    have ij : a i ≠ a j := by rw [ai, aj]; decide
    have il : a i ≠ a l := by rw [ai, al]; decide
    have jl : a j ≠ a l := by rw [aj, al]; decide
    exact ⟨i, hi, j, hj, l, hl, fun e => ij (congrArg a e), fun e => il (congrArg a e),
      fun e => jl (congrArg a e), fi, fj, fl, ij, il, jl⟩
  · rintro ⟨i, hi, j, hj, l, hl, nij, nil, njl, fi, fj, fl, ij, il, jl⟩ c
    rcases rainbowSurj (a i) (a j) (a l) c ij il jl with rfl | rfl | rfl
    · exact ⟨i, hi, fi, rfl⟩
    · exact ⟨j, hj, fj, rfl⟩
    · exact ⟨l, hl, fl, rfl⟩

theorem listTriples {I : Type*} [DecidableEq I] (M : I → Colour → Bool)
    (i j l : I) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (test : Colour → Colour → Colour → Prop) :
    (∃ x : I → Colour, (∀ r, M r (x r) = true) ∧ test (x i) (x j) (x l)) ↔
    (∀ r, ∃ c, M r c = true) ∧
      ∃ a b c, M i a = true ∧ M j b = true ∧ M l c = true ∧ test a b c := by
  constructor
  · rintro ⟨x, hx, htest⟩
    exact ⟨fun r => ⟨x r, hx r⟩, x i, x j, x l, hx i, hx j, hx l, htest⟩
  · rintro ⟨hM, a, b, c, hA, hB, hC, htest⟩
    classical
    choose w hw using hM
    let x := Function.update (Function.update (Function.update w i a) j b) l c
    have ha : x i = a := by simp [x, ij, il]
    have hb : x j = b := by simp [x, jl]
    have hc : x l = c := by simp [x]
    refine ⟨x, ?_, by simpa only [ha,hb,hc] using htest⟩
    intro r
    by_cases hir : r = i
    · subst r; simpa [ha] using hA
    by_cases hjr : r = j
    · subst r; simpa [hb] using hB
    by_cases hlr : r = l
    · subst r; simpa [hc] using hC
    simpa [x, hir, hjr, hlr] using hw r

abbrev Trial (k m : Nat) := Fin m × (Fin k × Fin k × Fin k)
abbrev Colours := Colour × Colour × Colour
abbrev Literal (k : Nat) := Fin k × Colour
abbrev Clause (k : Nat) := Literal k × Literal k × Literal k

def distinctPins {k m : Nat} (p : Trial k m) : Prop :=
  p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2

def validTrial {k m : Nat} (N : Fin m → Finset (Fin k)) (p : Trial k m) : Prop :=
  distinctPins p ∧ p.2.1 ∈ N p.1 ∧ p.2.2.1 ∈ N p.1 ∧ p.2.2.2 ∈ N p.1

def outside {k m : Nat} (X : Finset (Fin k)) (p : Trial k m) : Prop :=
  p.2.1 ∉ X ∧ p.2.2.1 ∉ X ∧ p.2.2.2 ∉ X

def wordVals {k m : Nat} (p : Trial k m) (x : Word k) : Colours :=
  (x p.2.1, x p.2.2.1, x p.2.2.2)

def paints {k m : Nat} (g : Fin m → Fin k → Colour ≃ Colour)
    (p : Trial k m) (v : Colours) : Prop :=
  rainbow (g p.1 p.2.1 v.1) (g p.1 p.2.2.1 v.2.1) (g p.1 p.2.2.2 v.2.2)

def allowed {k m : Nat} (h : Fin m → Fin k → Option Colour)
    (p : Trial k m) (v : Colours) : Prop :=
  h p.1 p.2.1 ≠ some v.1 ∧ h p.1 p.2.2.1 ≠ some v.2.1 ∧ h p.1 p.2.2.2 ≠ some v.2.2

def atoms {k m : Nat} (p : Trial k m) (v : Colours) : Clause k :=
  ((p.2.1, v.1), (p.2.2.1,v.2.1), (p.2.2.2,v.2.2))

def wordMatch {k : Nat} (x : Word k) (e : Clause k) : Prop :=
  x e.1.1 = e.1.2 ∧ x e.2.1.1 = e.2.1.2 ∧ x e.2.2.1 = e.2.2.2

def listMatch {k : Nat} (M : Fin k → Colour → Bool) (e : Clause k) : Prop :=
  M e.1.1 e.1.2 = true ∧ M e.2.1.1 e.2.1.2 = true ∧ M e.2.2.1 e.2.2.2 = true

def boundaryWord {k m : Nat} (N : Fin m → Finset (Fin k))
    (g : Fin m → Fin k → Colour ≃ Colour) (h : Fin m → Fin k → Option Colour)
    (x : Word k) : Prop :=
  ∃ s : Fin m, ∀ c : Colour, ∃ i ∈ N s, h s i ≠ some (x i) ∧ g s i (x i) = c

theorem boundaryTrial {k m : Nat} (N : Fin m → Finset (Fin k))
    (g : Fin m → Fin k → Colour ≃ Colour) (h : Fin m → Fin k → Option Colour) (x : Word k) :
    boundaryWord N g h x ↔
    ∃ p : Trial k m, validTrial N p ∧ allowed h p (wordVals p x) ∧ paints g p (wordVals p x) := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨i, hi, j, hj, l, hl, ij, il, jl, ha, hb, hc, ab, ac, bc⟩ :=
      (starTriples (N s) (fun i => g s i (x i)) (fun i => h s i ≠ some (x i))).mp hs
    exact ⟨(s,i,j,l), ⟨⟨ij,il,jl⟩,hi,hj,hl⟩, ⟨ha,hb,hc⟩, ⟨ab,ac,bc⟩⟩
  · rintro ⟨⟨s,i,j,l⟩,⟨⟨ij,il,jl⟩,hi,hj,hl⟩,⟨ha,hb,hc⟩,⟨ab,ac,bc⟩⟩
    exact ⟨s, (starTriples (N s) (fun i => g s i (x i)) (fun i => h s i ≠ some (x i))).mpr
      ⟨i,hi,j,hj,l,hl,ij,il,jl,ha,hb,hc,ab,ac,bc⟩⟩

theorem placedFirst {k m : Nat} (X : Finset (Fin k)) (N : Fin m → Finset (Fin k))
    (g : Fin m → Fin k → Colour ≃ Colour) (h : Fin m → Fin k → Option Colour) (x : Word k)
    (p : Trial k m) (hp : validTrial N p) (hX : ¬ outside X p)
    (a : allowed h p (wordVals p x)) (r : paints g p (wordVals p x)) :
    ∃ q : Trial k m, q.2.1 ∈ X ∧ validTrial N q ∧ allowed h q (wordVals q x) ∧ paints g q (wordVals q x) := by
  rcases p with ⟨s,i,j,l⟩
  rcases hp with ⟨⟨ij,il,jl⟩,hi,hj,hl⟩
  rcases a with ⟨ai,aj,al⟩
  rcases r with ⟨ri,rj,rl⟩
  by_cases hI : i ∈ X
  · exact ⟨(s,i,j,l), hI, ⟨⟨ij,il,jl⟩,hi,hj,hl⟩, ⟨ai,aj,al⟩, ⟨ri,rj,rl⟩⟩
  by_cases hJ : j ∈ X
  · exact ⟨(s,j,i,l), hJ, ⟨⟨ij.symm,jl,il⟩,hj,hi,hl⟩, ⟨aj,ai,al⟩, ⟨ri.symm,rl,rj⟩⟩
  have hL : l ∈ X := by by_contra hn; exact hX ⟨hI,hJ,hn⟩
  exact ⟨(s,l,i,j), hL, ⟨⟨il.symm,jl.symm,ij⟩,hl,hi,hj⟩, ⟨al,ai,aj⟩, ⟨rj.symm,rl.symm,ri⟩⟩

noncomputable def clauses {k m : Nat} (ps : Finset (Trial k m))
    (keep : Trial k m → Colours → Prop) : Finset (Clause k) := by
  classical
  exact ((ps ×ˢ Finset.univ).filter (fun q => keep q.1 q.2)).image (fun q => atoms q.1 q.2)

theorem memClauses {k m : Nat} (ps : Finset (Trial k m)) (keep : Trial k m → Colours → Prop)
    (e : Clause k) : e ∈ clauses ps keep ↔ ∃ p ∈ ps, ∃ v, keep p v ∧ atoms p v = e := by
  classical
  simp only [clauses, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true, Prod.exists, and_assoc]
  aesop

theorem clausesMeaning {k m : Nat} (ps : Finset (Trial k m)) (keep : Trial k m → Colours → Prop)
    (x : Word k) :
    (∃ e ∈ clauses ps keep, wordMatch x e) ↔ ∃ p ∈ ps, keep p (wordVals p x) := by
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨p,hp,v,hk,rfl⟩ := (memClauses ps keep _).mp he
    obtain ⟨a,b,c⟩ := v
    obtain ⟨ea,eb,ec⟩ := hx
    change x p.2.1 = a at ea
    change x p.2.2.1 = b at eb
    change x p.2.2.2 = c at ec
    exact ⟨p,hp, by simpa only [wordVals, ea, eb, ec] using hk⟩
  · rintro ⟨p,hp,hk⟩
    exact ⟨atoms p (wordVals p x), (memClauses ps keep _).mpr
      ⟨p,hp,wordVals p x,hk,rfl⟩, rfl,rfl,rfl⟩

theorem clausesBound {k m : Nat} (ps : Finset (Trial k m)) (keep : Trial k m → Colours → Prop) :
    (clauses ps keep).card ≤ 27 * ps.card := by
  classical
  unfold clauses
  apply Finset.card_image_le.trans
  apply (Finset.card_filter_le _ _).trans
  simp [Finset.card_product, Colours, Nat.mul_comm]

theorem listEquiv {k : Nat} (S : Finset (Clause k))
    (hS : ∀ e ∈ S, e.1.1 ≠ e.2.1.1 ∧ e.1.1 ≠ e.2.2.1 ∧ e.2.1.1 ≠ e.2.2.1)
    (M : Fin k → Colour → Bool) :
    (∃ x : Word k, (∀ i, M i (x i) = true) ∧ ∃ e ∈ S, wordMatch x e) ↔
    (∀ i, ∃ c, M i c = true) ∧ ∃ e ∈ S, listMatch M e := by
  constructor
  · rintro ⟨x,hx,e,he,hmatch⟩
    refine ⟨fun i => ⟨x i,hx i⟩, e,he, ?_⟩
    exact ⟨hmatch.1 ▸ hx _, hmatch.2.1 ▸ hx _, hmatch.2.2 ▸ hx _⟩
  · rintro ⟨hM,e,he,ha,hb,hc⟩
    obtain ⟨a,b,c⟩ := hS e he
    obtain ⟨x,hx,hm⟩ := (listTriples M _ _ _ a b c
      (fun u v w => u = e.1.2 ∧ v = e.2.1.2 ∧ w = e.2.2.2)).mpr
        ⟨hM,e.1.2,e.2.1.2,e.2.2.2,ha,hb,hc,rfl,rfl,rfl⟩
    exact ⟨x,hx,e,he,hm⟩

theorem boundaryClauses {k m : Nat} (X : Finset (Fin k)) (N : Fin m → Finset (Fin k))
    (g : Fin m → Fin k → Colour ≃ Colour) (h : Fin m → Fin k → Option Colour)
    (hrel : ∀ s, ∀ i ∈ N s, i ∉ X → h s i = none) :
    ∃ S E : Finset (Clause k), S.card ≤ 27*(2*k+1)^2 ∧
      (∀ e ∈ E, e.1.1 ∈ X) ∧ ∀ M : Fin k → Colour → Bool,
      (∃ x : Word k, (∀ i, M i (x i) = true) ∧ boundaryWord N g h x) ↔
      (∀ i, ∃ c, M i c = true) ∧ ((∃ e ∈ S, listMatch M e) ∨ ∃ e ∈ E, listMatch M e) := by
  classical
  let clean := Finset.univ.filter (fun p => validTrial N p ∧ outside X p)
  let test (p : Trial k m) := transport p.2.1 p.2.2.1 p.2.2.2
    (g p.1 p.2.1) (g p.1 p.2.2.1) (g p.1 p.2.2.2)
  obtain ⟨keep, hk, hcard, hsparse⟩ := sparseTests clean test (fun p _ => transportMem _ _ _ _ _ _)
  let dirty := Finset.univ.filter (fun p : Trial k m => p.2.1 ∈ X ∧ validTrial N p)
  let S := clauses keep (paints g)
  let E := clauses dirty (fun p v => allowed h p v ∧ paints g p v)
  have cleanRel {p} (hp : p ∈ clean) (x : Word k) : allowed h p (wordVals p x) := by
    obtain ⟨⟨_,ha,hb,hc⟩,⟨ea,eb,ec⟩⟩ := (Finset.mem_filter.mp hp).2
    simp [allowed, hrel _ _ ha ea, hrel _ _ hb eb, hrel _ _ hc ec]
  have htest (p : Trial k m) (x : Word k) : test p x ≠ 0 ↔ paints g p (wordVals p x) := by
    simp [test, transport, rainbowValue, rainbow, paints, wordVals, ite_eq_right_iff]
  have hWord (x : Word k) : boundaryWord N g h x ↔ ∃ e ∈ S ∪ E, wordMatch x e := by
    rw [boundaryTrial, show (∃ e ∈ S ∪ E, wordMatch x e) =
      ((∃ e ∈ S, wordMatch x e) ∨ ∃ e ∈ E, wordMatch x e) by
        simp [Finset.mem_union, or_and_right, exists_or]]
    change _ ↔ (∃ e ∈ clauses keep _, wordMatch x e) ∨ ∃ e ∈ clauses dirty _, wordMatch x e
    rw [clausesMeaning, clausesMeaning]
    constructor
    · rintro ⟨p,hp,ha,hp'⟩
      by_cases hX : outside X p
      · left
        obtain ⟨q,hq,ht⟩ := (hsparse x).mpr
          ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hX⟩,(htest p x).mpr hp'⟩
        exact ⟨q,hq,(htest q x).mp ht⟩
      · right
        obtain ⟨q,hX,hq,h1,h2⟩ := placedFirst X N g h x p hp hX ha hp'
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX,hq⟩,h1,h2⟩
    · rintro (⟨p,hp,hr⟩ | ⟨p,hp,ha,hr⟩)
      · exact ⟨p, (Finset.mem_filter.mp (hk hp)).2.1, cleanRel (hk hp) x, hr⟩
      · exact ⟨p, (Finset.mem_filter.mp hp).2.2, ha, hr⟩
  have hpin (e : Clause k) (he : e ∈ S ∪ E) :
      e.1.1 ≠ e.2.1.1 ∧ e.1.1 ≠ e.2.2.1 ∧ e.2.1.1 ≠ e.2.2.1 := by
    rcases Finset.mem_union.mp he with hs | he
    · obtain ⟨p,hp,_,_,rfl⟩ := (memClauses keep _ e).mp hs
      exact (Finset.mem_filter.mp (hk hp)).2.1.1
    · obtain ⟨p,hp,_,_,rfl⟩ := (memClauses dirty _ e).mp he
      exact (Finset.mem_filter.mp hp).2.2.1
  refine ⟨S,E,(clausesBound keep _).trans (Nat.mul_le_mul_left _ hcard),?_,?_⟩
  · intro e he
    obtain ⟨p,hp,_,_,rfl⟩ := (memClauses dirty _ e).mp he
    exact (Finset.mem_filter.mp hp).2.1
  · intro M
    simp_rw [hWord]
    rw [listEquiv (S ∪ E) hpin]
    simp [Finset.mem_union, or_and_right, exists_or]

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_step_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWires w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, stepWires, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_step_prefix (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (gs.foldl stepWires w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (stepWires w g).length := by simp [stepWires]; omega
    rw [ih (stepWires w g) hi']
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
    simp only [stepWires]
    exact List.getElem_append_left hi

theorem wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWires x := rfl

theorem wires_len (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  foldl_step_len C.gates x

def Bld (b : Nat) :=
  {gs : List Gate // (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
    ReadsBack b ⟨gs, 0⟩}

def Bld.gates {b : Nat} (B : Bld b) := Subtype.val B

theorem Bld.hMono {b : Nat} (B : Bld b) :
    ∀ g ∈ B.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := B.property.1

theorem Bld.hRB {b : Nat} (B : Bld b) : ReadsBack b ⟨B.gates, 0⟩ := B.property.2

def Bld.val {b : Nat} (B : Bld b) (x : List Bool) (w : Nat) : Bool :=
  ((⟨B.gates, 0⟩ : Circuit).wires x).getD w false

def Bld.add {b : Nat} (B : Bld b) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hback : ∀ i ∈ g.inputs, i < b + B.gates.length) : Bld b :=
  ⟨B.gates ++ [g],
    by
      intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with h1 | rfl
      · exact B.hMono g' h1
      · exact hg,
    by
      intro j hj i hi
      have hj' : j < B.gates.length + 1 := by
        change j < (B.gates ++ [g]).length at hj; simpa using hj
      unfold gateAt at hi
      rw [List.getD_eq_getElem _ _ (by change j < (B.gates ++ [g]).length; simp; omega)] at hi
      by_cases hlt : j < B.gates.length
      · rw [List.getElem_append_left hlt] at hi
        have hi' : i ∈ (gateAt ⟨B.gates, 0⟩ j).inputs := by
          unfold gateAt; rw [List.getD_eq_getElem _ _ hlt]; exact hi
        exact B.hRB j hlt i hi'
      · have hjeq : j = B.gates.length := by omega
        rw [List.getElem_append_right (by omega : B.gates.length ≤ j)] at hi
        have hsub : j - B.gates.length = 0 := by omega
        simp only [hsub, List.getElem_cons_zero] at hi
        have := hback i hi; omega⟩

def Extends {b : Nat} (B₁ B₂ : Bld b) : Prop :=
  ∃ ext : List Gate, B₂.gates = B₁.gates ++ ext

theorem Extends.refl {b : Nat} (B : Bld b) : Extends B B := ⟨[], by simp⟩

theorem Extends.trans {b : Nat} {A B C : Bld b} (h1 : Extends A B) (h2 : Extends B C) :
    Extends A C := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩

theorem Extends.size_le {b : Nat} {A B : Bld b} (h : Extends A B) :
    A.gates.length ≤ B.gates.length := by
  rcases h with ⟨e, he⟩; simp [he]

theorem Extends.val_eq {b : Nat} {A B : Bld b} (h : Extends A B) {x : List Bool}
    (hx : x.length = b) {w : Nat} (hw : w < b + A.gates.length) :
    B.val x w = A.val x w := by
  rcases h with ⟨e, he⟩
  unfold Bld.val
  have h1 : ({ gates := B.gates, output := 0 } : Circuit).wires x =
      e.foldl stepWires (({ gates := A.gates, output := 0 } : Circuit).wires x) := by
    simp [wires_eq_foldl, he, List.foldl_append]
  rw [h1]
  apply foldl_step_prefix
  rw [wires_len, hx]; exact hw

theorem Bld.add_val_new {b : Nat} (B : Bld b) (g : Gate) (hg) (hback) (x : List Bool)
    (hx : x.length = b) :
    (B.add g hg hback).val x (b + B.gates.length) =
      g.op.eval (g.inputs.map fun i => B.val x i) := by
  let w := B.gates.foldl stepWires x
  have hw : w.length = b + B.gates.length := by simp [w, foldl_step_len, hx]
  change ((B.gates ++ [g]).foldl stepWires x).getD (b + B.gates.length) false = _
  rw [List.foldl_append]
  change (stepWires w g).getD (b + B.gates.length) false = _
  rw [← hw]
  simp [stepWires, Bld.val, wires_eq_foldl, w]

def Rep {b : Nat} {I : Type} (inp : I → List Bool) (B : Bld b) (w : Nat) (P : I → Prop) : Prop :=
  w < b + B.gates.length ∧ ∀ i, (B.val (inp i) w = true ↔ P i)

theorem Rep.ext {b : Nat} {I : Type} {inp : I → List Bool} {A B : Bld b} {w : Nat}
    {P : I → Prop} (hr : Rep inp A w P) (h : Extends A B) (hl : ∀ i, (inp i).length = b) :
    Rep inp B w P :=
  ⟨lt_of_lt_of_le hr.1 (Nat.add_le_add_left h.size_le b), fun i => by
    rw [h.val_eq (hl i) hr.1]; exact hr.2 i⟩

theorem Rep.congr {b : Nat} {I : Type} {inp : I → List Bool} {B : Bld b} {w : Nat}
    {P Q : I → Prop} (hr : Rep inp B w P) (h : ∀ i, P i ↔ Q i) : Rep inp B w Q :=
  ⟨hr.1, fun i => (hr.2 i).trans (h i)⟩

def depthStep (w : List Nat) (g : Gate) : List Nat :=
  w ++ [(g.inputs.map fun i => w.getD i 0).foldr max 0 + 1]

def Bld.depth {m : Nat} (B : Bld m) (w : Nat) : Nat :=
  ((⟨B.gates, 0⟩ : Circuit).depths m).getD w 0

theorem depthFoldLen (gs : List Gate) (w : List Nat) :
    (gs.foldl depthStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih, depthStep]; omega

theorem depthFoldPrefix (gs : List Gate) (w : List Nat) {i : Nat} (hi : i < w.length) :
    (gs.foldl depthStep w).getD i 0 = w.getD i 0 := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (depthStep w g).length := by simp [depthStep]; omega
    rw [ih _ hi']
    exact List.getD_append _ _ _ _ hi

theorem Bld.depthsEq {m : Nat} (B : Bld m) :
    (⟨B.gates, 0⟩ : Circuit).depths m = B.gates.foldl depthStep (List.replicate m 0) := rfl

theorem Extends.depth_eq {m : Nat} {B C : Bld m} (e : Extends B C) {i : Nat}
    (hi : i < m+B.gates.length) : C.depth i = B.depth i := by
  obtain ⟨gs,hgs⟩ := e
  unfold Bld.depth
  rw [C.depthsEq, B.depthsEq, hgs, List.foldl_append]
  apply depthFoldPrefix
  simpa [depthFoldLen] using hi

theorem Bld.addDepth {m : Nat} (B : Bld m) (g : Gate) (hg) (hback) :
    (B.add g hg hback).depth (m + B.gates.length) =
      (g.inputs.map B.depth).foldr max 0 + 1 := by
  let w := B.gates.foldl depthStep (List.replicate m 0)
  have hw : w.length = m + B.gates.length := by simp [w, depthFoldLen]
  change ((B.gates ++ [g]).foldl depthStep (List.replicate m 0)).getD (m+B.gates.length) 0 = _
  rw [List.foldl_append, ← hw]
  change (depthStep w g).getD w.length 0 = (g.inputs.map fun i => w.getD i 0).foldr max 0 + 1
  simp [depthStep]

def RepD {m : Nat} {I : Type} (inp : I → List Bool) (B : Bld m) (w : Nat)
    (P : I → Prop) (d : Nat) : Prop := Rep inp B w P ∧ B.depth w ≤ d

theorem RepD.ext {m : Nat} {I : Type} {inp : I → List Bool} {B C : Bld m}
    {w : Nat} {P : I → Prop} {d : Nat} (h : RepD inp B w P d) (e : Extends B C)
    (hl : ∀ i, (inp i).length = m) : RepD inp C w P d :=
  ⟨h.1.ext e hl, by rw [e.depth_eq h.1.1]; exact h.2⟩

theorem RepD.weakenDepth {m : Nat} {I : Type} {inp : I → List Bool} {B : Bld m}
    {w : Nat} {P : I → Prop} {d D : Nat} (h : RepD inp B w P d) (hle : d ≤ D) :
    RepD inp B w P D := ⟨h.1, h.2.trans hle⟩

theorem RepD.congr {m : Nat} {I : Type} {inp : I → List Bool} {B : Bld m}
    {w : Nat} {P Q : I → Prop} {d : Nat} (h : RepD inp B w P d) (he : ∀ i, P i ↔ Q i) :
    RepD inp B w Q d := ⟨h.1.congr he, h.2⟩

def joinProp (b : Bool) (P Q : Prop) : Prop := if b then P ∧ Q else P ∨ Q

theorem bldJoin {m : Nat} {I : Type} {inp : I → List Bool}
    (hl : ∀ i, (inp i).length = m) (B : Bld m) (b : Bool) {u v : Nat} {P Q : I → Prop} {d : Nat}
    (hu : RepD inp B u P d) (hv : RepD inp B v Q d) :
    ∃ (C : Bld m) (w : Nat), Extends B C ∧ C.gates.length = B.gates.length + 1 ∧
      RepD inp C w (fun i => joinProp b (P i) (Q i)) (d+1) := by
  let g : Gate := ⟨if b then .and else .or, [u,v]⟩
  have hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    cases b <;> simp [g]
  have hb : ∀ i ∈ g.inputs, i < m+B.gates.length := by
    intro i hi
    simp [g] at hi
    rcases hi with rfl | rfl
    · exact hu.1.1
    · exact hv.1.1
  refine ⟨B.add g hg hb,m+B.gates.length,⟨[g],rfl⟩, by simp [Bld.add, Bld.gates], ⟨?_, ?_⟩⟩
  · refine ⟨by simp [Bld.add,Bld.gates], fun i => ?_⟩
    rw [B.add_val_new _ _ _ _ (hl i)]
    cases b <;> simp [g, GateOp.eval, joinProp, hu.1.2 i, hv.1.2 i]
  · rw [B.addDepth]
    simp only [g, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero,
      Nat.add_le_add_iff_right, max_le_iff]
    exact ⟨hu.2, hv.2⟩

def aggregate {α I : Type} (b : Bool) (ls : List α) (P : α → I → Prop) (i : I) : Prop :=
  if b then ∀ a ∈ ls, P a i else ∃ a ∈ ls, P a i

theorem aggAppend {α I : Type} (b : Bool) (ls rs : List α) (P : α → I → Prop) (i : I) :
    joinProp b (aggregate b ls P i) (aggregate b rs P i) ↔ aggregate b (ls++rs) P i := by
  cases b <;> simp [joinProp, aggregate, List.mem_append, or_and_right, exists_or, or_imp, forall_and]

theorem bldBalanced {m : Nat} {I α : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = m)
    (b : Bool) (ws : α → Nat) (P : α → I → Prop) (u : Nat) :
    ∀ (fuel d : Nat) (ls : List α), ls.length ≤ 2^fuel →
    ∀ (B : Bld m), RepD inp B u (fun _ => b = true) d →
      (∀ a ∈ ls, RepD inp B (ws a) (P a) d) →
    ∃ (C : Bld m) (w : Nat), Extends B C ∧ C.gates.length ≤ B.gates.length + (ls.length-1) ∧
      RepD inp C w (aggregate b ls P) (d+fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d ls hls B hu hw
    simp only [pow_zero] at hls
    rcases ls with _ | ⟨a, _ | ⟨c, ls⟩⟩
    · refine ⟨B,u,Extends.refl _,by simp, hu.congr ?_⟩
      intro i
      cases b <;> simp [aggregate]
    · refine ⟨B,ws a,Extends.refl _,by simp, (hw a (by simp)).congr ?_⟩
      intro i
      cases b <;> simp [aggregate]
    · simp at hls
  | succ f ih =>
    intro d ls hls B hu hw
    by_cases hs : ls.length ≤ 2^f
    · obtain ⟨C,w,e,hs',hw'⟩ := ih d ls hs B hu hw
      exact ⟨C,w,e,hs',hw'.weakenDepth (by omega)⟩
    · let ls₁ := ls.take (2^f)
      let ls₂ := ls.drop (2^f)
      have hsplit : ls₁ ++ ls₂ = ls := List.take_append_drop _ _
      have hlen : ls₁.length + ls₂.length = ls.length := by
        rw [← hsplit,List.length_append]
      have hls₁ : ls₁.length = 2^f := by simp [ls₁, Nat.min_eq_left (by omega : 2^f ≤ ls.length)]
      have hlarge : ls.length ≤ 2^f * 2 := by simpa [pow_succ] using hls
      have hpos : 0 < 2^f := by positivity
      have s₁ : ls₁.length ≤ 2^f := by omega
      have s₂ : ls₂.length ≤ 2^f := by omega
      have hh₁ : ∀ a ∈ ls₁, a ∈ ls := by
        intro a ha
        rw [← hsplit]
        exact List.mem_append_left _ ha
      have hh₂ : ∀ a ∈ ls₂, a ∈ ls := by
        intro a ha
        rw [← hsplit]
        exact List.mem_append_right _ ha
      obtain ⟨C₁,w₁,e₁,b₁,r₁⟩ := ih d ls₁ s₁ B hu (fun a ha => hw a (hh₁ a ha))
      obtain ⟨C₂,w₂,e₂,b₂,r₂⟩ := ih d ls₂ s₂ C₁ (hu.ext e₁ hl)
        (fun a ha => (hw a (hh₂ a ha)).ext e₁ hl)
      obtain ⟨C,w,e,bound,hr⟩ := bldJoin hl C₂ b (r₁.ext e₂ hl) r₂
      refine ⟨C,w,e₁.trans (e₂.trans e),by omega,?_⟩
      have hconv : (fun i => joinProp b (aggregate b ls₁ P i) (aggregate b ls₂ P i)) =
          aggregate b ls P := by
        funext i
        exact propext (hsplit ▸ aggAppend b ls₁ ls₂ P i)
      rw [hconv] at hr
      exact hr

theorem bldEachD {m : Nat} {I α : Type} {inp : I → List Bool}
    (hl : ∀ i, (inp i).length = m) (s : Finset α) (cost d : Nat) (P : α → I → Prop) :
    ∀ (B : Bld m),
    (∀ C, Extends B C → ∀ a ∈ s, ∃ (D : Bld m) (w : Nat), Extends C D ∧
      D.gates.length ≤ C.gates.length + cost ∧ RepD inp D w (P a) d) →
    ∃ (C : Bld m) (ws : α → Nat), Extends B C ∧
      C.gates.length ≤ B.gates.length + s.card*cost ∧ ∀ a ∈ s, RepD inp C (ws a) (P a) d := by
  classical
  induction s using Finset.induction_on with
  | empty => intro B _; exact ⟨B,fun _ => 0,Extends.refl B,by simp,by simp⟩
  | insert a s ha ih =>
    intro B step
    obtain ⟨C,w,e,hC,rC⟩ := step B (Extends.refl _) a (Finset.mem_insert_self _ _)
    obtain ⟨D,ws,e',hD,rD⟩ := ih C (fun E hE p hp =>
      step E (e.trans hE) p (Finset.mem_insert_of_mem hp))
    refine ⟨D,Function.update ws a w,e.trans e',?_ ,?_⟩
    · rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
      omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rw [Function.update_self]
        exact rC.ext e' hl
      · have hn : p ≠ a := fun h => ha (h ▸ hp')
        rw [Function.update_of_ne hn]
        exact rD p hp'

theorem bldFinset {m : Nat} {I α : Type} {inp : I → List Bool}
    (hl : ∀ i, (inp i).length = m) (b : Bool) (ws : α → Nat) (P : α → I → Prop)
    (s : Finset α) (fuel d : Nat) (hcard : s.card ≤ 2^fuel)
    (B : Bld m) {u : Nat} (hu : RepD inp B u (fun _ => b = true) d)
    (hw : ∀ a ∈ s, RepD inp B (ws a) (P a) d) :
    ∃ (C : Bld m) (w : Nat), Extends B C ∧ C.gates.length ≤ B.gates.length + s.card ∧
      RepD inp C w (fun i => if b then ∀ a ∈ s, P a i else ∃ a ∈ s, P a i) (d+fuel) := by
  obtain ⟨C,w,e,cs,rw⟩ := bldBalanced hl b ws P u fuel d s.toList
    (by simpa using hcard) B hu (fun a ha => hw a (Finset.mem_toList.mp ha))
  refine ⟨C,w,e,?_ ,rw.congr (by intro i; simp [aggregate])⟩
  rw [Finset.length_toList] at cs
  omega

def Bld.empty (m : Nat) : Bld m := ⟨[],by simp,by intro j hj; exact (Nat.not_lt_zero _ hj).elim⟩

theorem bldStart {m : Nat} {I : Type} {inp : I → List Bool}
    (hl : ∀ i, (inp i).length = m) :
    ∃ (B : Bld m) (F T : Nat), B.gates.length = 2 ∧
      RepD inp B F (fun _ => False) 1 ∧ RepD inp B T (fun _ => True) 1 := by
  let E := Bld.empty m
  let g₀ : Gate := ⟨.or, []⟩
  let g₁ : Gate := ⟨.and, []⟩
  let D := E.add g₀ (by simp [g₀]) (by simp [g₀])
  let B := D.add g₁ (by simp [g₁]) (by simp [g₁])
  have hE : E.gates.length = 0 := rfl
  have hD : D.gates.length = 1 := rfl
  have hB : B.gates.length = 2 := rfl
  have he : Extends D B := ⟨[g₁],rfl⟩
  have h₀ : RepD inp D (m+E.gates.length) (fun _ => False) 1 := by
    refine ⟨⟨by rw [hE,hD]; omega,fun i => ?_⟩,?_⟩
    · rw [show D.val (inp i) (m+E.gates.length) = false from E.add_val_new _ _ _ _ (hl i)]
      simp
    · rw [show D.depth (m+E.gates.length) = 1 from E.addDepth _ _ _]
  refine ⟨B,_,m+D.gates.length,hB,h₀.ext he hl,⟨⟨by rw [hD,hB]; omega,fun i => ?_⟩,?_⟩⟩
  · rw [show B.val (inp i) (m+D.gates.length) = true from D.add_val_new _ _ _ _ (hl i)]
    simp
  · rw [show B.depth (m+D.gates.length) = 1 from D.addDepth _ _ _]

noncomputable def alphabet (k : Nat) : Literal k ≃ Fin (3*k) :=
  Fintype.equivFinOfCardEq (by simp [Literal, Fintype.card_prod, Nat.mul_comm])

def blocks (k d : Nat) : Nat := 3*k/d+1

noncomputable def slot {k d : Nat} (b : Fin (blocks k d)) (p : Fin d) : Option (Literal k) :=
  let n := b.val*d+p.val
  if h : n < 3*k then some ((alphabet k).symm ⟨n,h⟩) else none

theorem findSlot {k d : Nat} (hd : 0 < d) (l : Literal k) :
    ∃ (b : Fin (blocks k d)) (p : Fin d), slot b p = some l := by
  let n := (alphabet k l).val
  have hn : n < 3*k := (alphabet k l).isLt
  have hq : n/d < blocks k d := Nat.lt_succ_of_le (Nat.div_le_div_right hn.le)
  let b : Fin (blocks k d) := ⟨n/d,hq⟩
  let p : Fin d := ⟨n%d,Nat.mod_lt n hd⟩
  have e : b.val*d+p.val = n := by
    dsimp [b,p]
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div n d
  refine ⟨b,p,?_⟩
  unfold slot
  simp only [e, hn, dite_true]
  have eq : (⟨n,hn⟩ : Fin (3*k)) = alphabet k l := Fin.ext rfl
  rw [eq]
  simp

def hasLit {k : Nat} (M : Fin k → Colour → Bool) (a : Literal k) : Prop := M a.1 a.2 = true

def hasSlot {k d : Nat} (M : Fin k → Colour → Bool) (b : Fin (blocks k d)) (p : Fin d) : Prop :=
  (slot b p).elim False (hasLit M)

noncomputable def maskFor {k d : Nat} (E : Finset (Clause k)) (a b : Literal k)
    (blk : Fin (blocks k d)) (p : Fin d) : Bool := by
  classical
  exact decide (∃ c, slot blk p = some c ∧ (a,b,c) ∈ E)

theorem groupedThird {k d : Nat} (hd : 0 < d) (E : Finset (Clause k))
    (a b : Literal k) (M : Fin k → Colour → Bool) :
    (∃ (blk : Fin (blocks k d)) (p : Fin d), maskFor E a b blk p = true ∧ hasSlot M blk p) ↔
    ∃ c, (a,b,c) ∈ E ∧ hasLit M c := by
  classical
  constructor
  · rintro ⟨blk,p,hmask,hs⟩
    have h' : ∃ c, slot blk p = some c ∧ (a,b,c) ∈ E := by simpa [maskFor] using hmask
    obtain ⟨c,hc,hE⟩ := h'
    exact ⟨c,hE,by simpa [hasSlot,hc] using hs⟩
  · rintro ⟨c,hE,hc⟩
    obtain ⟨blk,p,hs⟩ := findSlot hd c
    refine ⟨blk,p,?_,by simpa [hasSlot,hs] using hc⟩
    simpa [maskFor] using (show ∃ l, slot blk p = some l ∧ (a,b,l) ∈ E from ⟨c,hs,hE⟩)

theorem blocksBudget (k d : Nat) : blocks k d * d ≤ 3*k+d := by
  rw [blocks, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self (3*k) d) _

theorem flat_len {k L : Nat} (g : Fin k → List Bool) (hg : ∀ r, (g r).length = L) :
    (List.ofFn g).flatten.length = k * L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih _ (fun r => hg _), hg]
    ring

theorem flat_getD {k L : Nat} (g : Fin k → List Bool) (hg : ∀ r, (g r).length = L)
    (r : Fin k) (t : Nat) (ht : t < L) :
    (List.ofFn g).flatten.getD (L * r.val + t) false = (g r).getD t false := by
  induction k with
  | zero => exact r.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by rw [hg]; exact ht)]
    · have h1 : L * (r'.succ).val + t = L + (L * r'.val + t) := by
        rw [Fin.val_succ, Nat.mul_succ]; omega
      rw [h1, List.getD_append_right _ _ _ _ (by rw [hg]; omega)]
      have h2 : L + (L * r'.val + t) - (g 0).length = L * r'.val + t := by rw [hg]; omega
      rw [h2]
      exact ih (fun i => g i.succ) (fun r => hg _) r'

def gridBits {k w : Nat} (f : Fin k → Fin w → Bool) : List Bool :=
  (List.ofFn (fun i => List.ofFn (f i))).flatten

theorem gridBitsLen {k w : Nat} (f : Fin k → Fin w → Bool) :
    (gridBits f).length = k*w :=
  flat_len _ (by simp)

theorem gridIdx {k w : Nat} (i : Fin k) (j : Fin w) : w*i.val+j.val < k*w := by
  calc
    _ < w*i.val+w := Nat.add_lt_add_left j.isLt _
    _ = w*(i.val+1) := by ring
    _ ≤ w*k := Nat.mul_le_mul_left _ i.isLt
    _ = k*w := Nat.mul_comm _ _

theorem gridBitsGet {k w : Nat} (f : Fin k → Fin w → Bool) (i : Fin k) (j : Fin w) :
    (gridBits f).getD (w*i.val+j.val) false = f i j := by
  unfold gridBits
  rw [flat_getD _ (by simp) i _ j.isLt]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

abbrev Lists (k : Nat) := Fin k → Colour → Bool

def literals {k : Nat} (M : Lists k) : List Bool := gridBits M

def wire {k : Nat} (a : Literal k) : Nat := 3*a.1.val+a.2.val

theorem inputLen {k : Nat} (M : Lists k) : (literals M).length = 3*k := by
  simp [literals, gridBitsLen, Nat.mul_comm]

theorem inputD {k : Nat} (B : Bld (3*k)) (a : Literal k) :
    RepD (@literals k) B (wire a) (fun M => hasLit M a) 0 := by
  have ha : wire a < 3*k := by simpa [wire, Nat.mul_comm k] using gridIdx a.1 a.2
  refine ⟨⟨by omega, fun M => ?_⟩, ?_⟩
  · rw [Bld.val, wires_eq_foldl, foldl_step_prefix _ _
      (by rw [inputLen]; exact ha)]
    exact congrArg (· = true) (gridBitsGet M a.1 a.2) |>.to_iff
  · rw [Bld.depth, B.depthsEq, depthFoldPrefix _ _
      (by simpa using ha)]
    simp

theorem threeTerm {k : Nat} (B : Bld (3*k)) (p : Clause k) :
    ∃ (C : Bld (3*k)) (out : Nat), Extends B C ∧ C.gates.length = B.gates.length+2 ∧
      RepD (@literals k) C out (fun M => listMatch M p) 2 := by
  obtain ⟨C,w,e,hC,rC⟩ := bldJoin inputLen B true (inputD B p.2.1) (inputD B p.2.2)
  obtain ⟨D,w',e',hD,rD⟩ := bldJoin inputLen C true
    ((inputD C p.1).weakenDepth (by decide)) rC
  exact ⟨D,w',e.trans e',by omega,rD.congr (fun _ => by rfl)⟩

theorem compileClean {k : Nat} (B : Bld (3*k)) (S : Finset (Clause k)) (L : Nat)
    (hL : S.card ≤ 2^L) {f : Nat} (hF : RepD (@literals k) B f (fun _ => False) 1) :
    ∃ (C : Bld (3*k)) (w : Nat), Extends B C ∧ C.gates.length ≤ B.gates.length+3*S.card ∧
      RepD (@literals k) C w (fun M => ∃ e ∈ S, listMatch M e) (2+L) := by
  obtain ⟨C,ws,e,hC,rC⟩ := bldEachD inputLen S 2 2 (fun p M => listMatch M p) B (by
    intro D _ p _
    obtain ⟨Z,w,e,hZ,rZ⟩ := threeTerm D p
    exact ⟨Z,w,e,hZ.le,rZ⟩)
  obtain ⟨D,w,e',hD,rD⟩ := bldFinset inputLen false ws (fun p M => listMatch M p)
    S L 2 hL C (((hF.ext e inputLen).weakenDepth (by decide)).congr (by simp)) rC
  refine ⟨D,w,e.trans e',?_,rD.congr (fun _ => by simp)⟩
  omega

theorem compileNonempty {k : Nat} (B : Bld (3*k)) (L : Nat)
    (hL : k ≤ 2^L) {f t : Nat} (hF : RepD (@literals k) B f (fun _ => False) 1)
    (hT : RepD (@literals k) B t (fun _ => True) 1) :
    ∃ (C : Bld (3*k)) (w : Nat), Extends B C ∧ C.gates.length ≤ B.gates.length+4*k ∧
      RepD (@literals k) C w (fun M => ∀ i, ∃ c, M i c = true) (3+L) := by
  obtain ⟨C,ws,e,hC,rC⟩ := bldEachD inputLen (Finset.univ : Finset (Fin k))
    3 3 (fun i M => ∃ c, M i c = true) B (by
      intro D e i _
      obtain ⟨Z,w,ext,hZ,rZ⟩ := bldFinset inputLen false (fun c => wire (i,c))
        (fun c M => M i c = true) (Finset.univ : Finset Colour) 2 1 (by decide) D
        ((hF.ext e inputLen).congr (by simp)) (fun c _ => (inputD D (i,c)).weakenDepth (by decide))
      exact ⟨Z,w,ext,by simpa using hZ,rZ.congr (by simp)⟩)
  obtain ⟨D,w,e',hD,rD⟩ := bldFinset inputLen true ws (fun i M => ∃ c, M i c = true)
    (Finset.univ : Finset (Fin k)) L 3 (by simpa using hL) C
    (((hT.ext e inputLen).weakenDepth (by decide)).congr (by simp)) rC
  simp only [Finset.card_univ,Fintype.card_fin] at hC hD
  exact ⟨D,w,e.trans e',by omega,rD.congr (by simp)⟩

abbrev Mask (d : Nat) := Fin d → Bool
abbrev BlockIndex (k d : Nat) := Fin (blocks k d) × Mask d

def maskSpec {k d : Nat} (p : BlockIndex k d) (M : Lists k) : Prop :=
  ∃ j : Fin d, p.2 j = true ∧ hasSlot M p.1 j

theorem compileBlocks {k d : Nat} (B : Bld (3*k)) {f : Nat}
    (hF : RepD (@literals k) B f (fun _ => False) 1) :
    ∃ (C : Bld (3*k)) (ws : BlockIndex k d → Nat), Extends B C ∧
      C.gates.length ≤ B.gates.length + blocks k d * 2^d * d ∧
      ∀ p, RepD (@literals k) C (ws p) (maskSpec p) (1+d) := by
  classical
  obtain ⟨C,ws,e,hC,rC⟩ := bldEachD inputLen (Finset.univ : Finset (BlockIndex k d))
    d (1+d) maskSpec B (by
      intro D e p _
      let ps : Finset (Fin d) := Finset.univ.filter (fun j => p.2 j = true)
      let ow (j : Fin d) := (slot p.1 j).elim f wire
      have hp : ps.card ≤ d := by
        simpa [ps] using Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun j => p.2 j = true)
      have hr : ∀ j ∈ ps, RepD (@literals k) D (ow j) (fun M => hasSlot M p.1 j) 1 := by
        intro j _
        cases hs : slot p.1 j with
        | none =>
          simpa [ow, hasSlot, hs] using hF.ext e inputLen
        | some z =>
          simpa [ow, hasSlot, hs] using (inputD D z).weakenDepth (by decide : 0 ≤ 1)
      obtain ⟨Z,w,ext,hZ,rZ⟩ := bldFinset inputLen false ow
        (fun j M => hasSlot M p.1 j) ps d 1 (hp.trans (Nat.lt_two_pow_self (n := d)).le) D
        ((hF.ext e inputLen).congr (by simp)) hr
      exact ⟨Z,w,ext,by omega,rZ.congr (by intro _; simp [ps,maskSpec])⟩)
  refine ⟨C,ws,e,?_,fun p => rC p (Finset.mem_univ _)⟩
  simpa [BlockIndex,Mask,Fintype.card_prod,Fintype.card_fun] using hC

abbrev FirstPair {k : Nat} (X : Finset (Fin k)) := (↥X × Colour) × Literal k

def first {k : Nat} {X : Finset (Fin k)} (p : FirstPair X) : Literal k := (p.1.1.val,p.1.2)

def pairSpec {k : Nat} {X : Finset (Fin k)} (E : Finset (Clause k)) (p : FirstPair X) (M : Lists k) : Prop :=
  hasLit M (first p) ∧ hasLit M p.2 ∧ ∃ c, (first p,p.2,c) ∈ E ∧ hasLit M c

theorem pairCount {k : Nat} (X : Finset (Fin k)) :
    Fintype.card (FirstPair X) = 9*X.card*k := by
  simp [FirstPair,Literal,Colour,Nat.mul_comm,Nat.mul_left_comm]

theorem pairMeaning {k : Nat} (X : Finset (Fin k)) (E : Finset (Clause k))
    (hE : ∀ e ∈ E, e.1.1 ∈ X) (M : Lists k) :
    (∃ p : FirstPair X, pairSpec E p M) ↔ ∃ e ∈ E, listMatch M e := by
  constructor
  · rintro ⟨p,ha,hb,c,he,hc⟩
    exact ⟨(first p,p.2,c),he,ha,hb,hc⟩
  · rintro ⟨⟨a,b,c⟩,he,ha,hb,hc⟩
    exact ⟨((⟨a.1,hE _ he⟩,a.2),b),ha,hb,c,he,hc⟩

theorem compileExceptional {k d : Nat} (hd : 0 < d) (B : Bld (3*k)) (L : Nat)
    (X : Finset (Fin k)) (E : Finset (Clause k)) (hE : ∀ e ∈ E, e.1.1 ∈ X)
    (hBlock : blocks k d ≤ 2^L) (hPairs : Fintype.card (FirstPair X) ≤ 2^L)
    {f : Nat} (hF : RepD (@literals k) B f (fun _ => False) 1)
    (table : BlockIndex k d → Nat) (hTab : ∀ p, RepD (@literals k) B (table p) (maskSpec p) (1+d)) :
    ∃ (C : Bld (3*k)) (w : Nat), Extends B C ∧
      C.gates.length ≤ B.gates.length + Fintype.card (FirstPair X)*(blocks k d+3) ∧
      RepD (@literals k) C w (fun M => ∃ e ∈ E, listMatch M e) (1+d+L+2+L) := by
  obtain ⟨C,ws,e,hC,rC⟩ := bldEachD inputLen (Finset.univ : Finset (FirstPair X))
    (blocks k d+2) (1+d+L+2) (pairSpec E) B (by
      intro D ext p _
      let select (b : Fin (blocks k d)) : BlockIndex k d := (b,maskFor E (first p) p.2 b)
      have falseD : RepD (@literals k) D f (fun _ => False) (1+d) :=
        (hF.ext ext inputLen).weakenDepth (by omega)
      obtain ⟨C₁,w,e₁,h₁,r₁⟩ := bldFinset inputLen false (table ∘ select) (maskSpec ∘ select)
        (Finset.univ : Finset (Fin (blocks k d))) L (1+d) (by simpa using hBlock) D
        (falseD.congr (by simp)) (fun b _ => (hTab (select b)).ext ext inputLen)
      have hThird : RepD (@literals k) C₁ w
          (fun M => ∃ c, (first p,p.2,c) ∈ E ∧ hasLit M c) (1+d+L) := by
        apply r₁.congr
        intro M
        simpa [select,maskSpec] using groupedThird hd E (first p) p.2 M
      obtain ⟨C₂,w₂,e₂,h₂,r₂⟩ := bldJoin inputLen C₁ true
        ((inputD C₁ p.2).weakenDepth (Nat.zero_le _)) hThird
      obtain ⟨C₃,w₃,e₃,h₃,r₃⟩ := bldJoin inputLen C₂ true
        ((inputD C₂ (first p)).weakenDepth (Nat.zero_le _)) r₂
      simp only [Finset.card_univ,Fintype.card_fin] at h₁
      exact ⟨C₃,w₃,e₁.trans (e₂.trans e₃),by omega,r₃.congr (by intro M; rfl)⟩)
  have falseC : RepD (@literals k) C f (fun _ => False) (1+d+L+2) :=
    (hF.ext e inputLen).weakenDepth (by omega)
  obtain ⟨D,w,ext,hD,rD⟩ := bldFinset inputLen false ws (pairSpec E)
    (Finset.univ : Finset (FirstPair X)) L (1+d+L+2) (by simpa using hPairs) C
    (falseC.congr (by simp)) rC
  refine ⟨D,w,e.trans ext,?_, ?_⟩
  · simp only [Finset.card_univ] at hC hD
    rw [Nat.mul_add] at hC ⊢
    exact hD.trans (Nat.add_le_add_right hC _) |>.trans (by omega)
  · exact rD.congr (fun M => by simpa using pairMeaning X E hE M)

theorem logBounds (k : Nat) :
    let d := Nat.log2 (k+2)
    0 < d ∧ 2^d ≤ k+2 ∧ k+2 < 2^(d+1) := by
  dsimp only
  rw [Nat.log2_eq_log_two]
  exact ⟨Nat.log_pos (by decide) (by omega),
    Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_of_log_lt (by decide) (by omega)⟩

theorem fineBound (k d x s : Nat) (hd : k+2 < 2^(d+1)) (hx : x ≤ k)
    (hs : s ≤ 27*(2*k+1)^2) :
    k ≤ 2^(2*d+9) ∧ blocks k d ≤ 2^(2*d+9) ∧
      9*x*k ≤ 2^(2*d+9) ∧ s ≤ 2^(2*d+9) := by
  let w := k+1
  have wp : 1 ≤ w := by omega
  have wq : w ≤ w^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left w wp
  have hBig : 108*w^2 ≤ 2^(2*d+9) := by
    have wl : w ≤ 2^(d+1) := by omega
    calc
      108*w^2 ≤ 128*(2^(d+1))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left wl _)
      _ = 2^((d+1)*2)*2^7 := by
        rw [pow_mul (2 : Nat) (d+1) 2]
        exact Nat.mul_comm _ _
      _ = 2^(2*d+9) := by rw [← pow_add]; congr 1; omega
  have hk : k ≤ w^2 := (show k ≤ w by omega).trans wq
  have hBlock : blocks k d ≤ 3*k+1 := by
    exact Nat.add_le_add_right (Nat.div_le_self (3*k) d) _
  have hP : 9*x*k ≤ 9*w^2 := by
    calc
      _ = 9*(x*k) := by rw [Nat.mul_assoc]
      _ ≤ 9*(w*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by rw [pow_two]
  have hS : 27*(2*k+1)^2 ≤ 108*w^2 := by
    calc
      _ ≤ 27*(2*w)^2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  exact ⟨(show k ≤ 108*w^2 by omega).trans hBig,
    (show blocks k d ≤ 108*w^2 by omega).trans hBig,
    (show 9*x*k ≤ 108*w^2 by omega).trans hBig, (hs.trans hS).trans hBig⟩

theorem sizeBudget (k d x s : Nat) (hd : 2^d ≤ k+2) (hx : x ≤ k)
    (hs : s ≤ 27*(2*k+1)^2) :
    (4+4*k+3*s+blocks k d*2^d*d+(9*x*k)*(blocks k d+3))*d ≤
       1024*(k+1)^2*(d+x) := by
  let w := k+1
  have dh : d ≤ 2*w := (Nat.lt_two_pow_self : d < 2^d).le.trans (by omega)
  have wp : 1 ≤ w := by omega
  have wq : w ≤ w^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left w wp
  have hS : s ≤ 108*w^2 := hs.trans (calc
    _ ≤ 27*(2*w)^2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring)
  have hb : blocks k d*d ≤ 5*w := (blocksBudget k d).trans (by omega)
  have hT : blocks k d*2^d*d ≤ 10*w^2 := by
    calc
      _ = (blocks k d*d)*2^d := by ring
      _ ≤ (5*w)*(2*w) := Nat.mul_le_mul hb (by omega)
      _ = _ := by ring
  have hb' : (blocks k d+3)*d ≤ 11*w := by rw [Nat.add_mul]; omega
  have hp : (9*x*k)*(blocks k d+3)*d ≤ 99*w^2*x := by
    calc
      _ = (9*x*k)*((blocks k d+3)*d) := by ring
      _ ≤ (9*x*w)*(11*w) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hb'
      _ = _ := by ring
  have hf : 4+4*k+3*s+blocks k d*2^d*d ≤ 338*w^2 := by omega
  calc
    _ = (4+4*k+3*s+blocks k d*2^d*d)*d + (9*x*k)*(blocks k d+3)*d := by rw [Nat.add_mul]
    _ ≤ (338*w^2)*d + (99*w^2)*x := Nat.add_le_add (Nat.mul_le_mul_right d hf) hp
    _ ≤ (1024*w^2)*d + (1024*w^2)*x := Nat.add_le_add
      (Nat.mul_le_mul_right d (Nat.mul_le_mul_right _ (by decide)))
      (Nat.mul_le_mul_right x (Nat.mul_le_mul_right _ (by decide)))
    _ = _ := by rw [Nat.mul_add]

end PEqualNP.Outside.L_lib_2938_aux

open PEqualNP.Outside.L_lib_2938_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_2938 : (∃ K : Nat, 0 < K ∧ ∀ k m : Nat,
  let I := Fin k
  let J := Fin m
  let C := Fin 3
  let d := Nat.log2 (k+2)
  ∀ (X : Finset I) (N : J → Finset I) (g : J → I → (C ≃ C))
    (hole : J → I → Option C),
    (∀ j, ∀ i ∈ N j, i ∉ X → hole j i = none) →
    ∃ A : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 A ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k) A ∧
      A.output < 3*k + A.size ∧ A.depth (3*k) ≤ K*d ∧
      A.size*d ≤ K*(k+1)^2*(d+X.card) ∧
      ∀ M : I → C → Bool,
        let wires := (List.ofFn fun i : I => List.ofFn (M i)).flatten
        A.eval wires = true ↔ ∃ x : I → C, (∀ i, M i (x i) = true) ∧
          ∃ j : J, ∀ c : C, ∃ i ∈ N j,
            hole j i ≠ some (x i) ∧ g j i (x i) = c) := by
  refine ⟨1024,by decide,?_⟩
  intro k m
  dsimp only
  intro X N g hole hrel
  let d := Nat.log2 (k+2)
  let L := 2*d+9
  have hd : 0 < d := (logBounds k).1
  have hlo : 2^d ≤ k+2 := (logBounds k).2.1
  have hhi : k+2 < 2^(d+1) := (logBounds k).2.2
  have hX : X.card ≤ k := by
    simpa using Finset.card_le_card (Finset.subset_univ X)
  obtain ⟨S,E,hcard,hfirst,hMeaning⟩ := boundaryClauses X N g hole hrel
  obtain ⟨hn,hb,hp,hs⟩ := fineBound k d X.card S.card hhi hX hcard
  have hPairs : Fintype.card (FirstPair X) ≤ 2^L := by rw [pairCount]; exact hp
  obtain ⟨B,uF,uT,hB,rF,rT⟩ := bldStart (@inputLen k)
  obtain ⟨B₁,table,e₁,h₁,r₁⟩ := compileBlocks (d := d) B rF
  obtain ⟨B₂,wE,e₂,h₂,r₂⟩ := compileExceptional hd B₁ L X E hfirst hb hPairs (rF.ext e₁ inputLen) table r₁
  have ext₂ := e₁.trans e₂
  obtain ⟨B₃,wS,e₃,h₃,r₃⟩ := compileClean B₂ S L hs (rF.ext ext₂ inputLen)
  have ext₃ := ext₂.trans e₃
  obtain ⟨B₄,wN,e₄,h₄,r₄⟩ := compileNonempty B₃ L hn (rF.ext ext₃ inputLen) (rT.ext ext₃ inputLen)
  let tailDepth := 1+d+L+2+L
  have rS : RepD (@literals k) B₄ wS (fun M => ∃ e ∈ S, listMatch M e) tailDepth :=
    (r₃.ext e₄ inputLen).weakenDepth (by dsimp [tailDepth]; omega)
  have rE : RepD (@literals k) B₄ wE (fun M => ∃ e ∈ E, listMatch M e) tailDepth :=
    r₂.ext (e₃.trans e₄) inputLen
  obtain ⟨B₅,wO,e₅,h₅,r₅⟩ := bldJoin inputLen B₄ false rS rE
  have rN : RepD (@literals k) B₅ wN (fun M => ∀ i, ∃ c, M i c = true) (tailDepth+1) :=
    (r₄.ext e₅ inputLen).weakenDepth (by dsimp [tailDepth]; omega)
  obtain ⟨B₆,wA,_,h₆,r₆⟩ := bldJoin inputLen B₅ true rN r₅
  let A : Circuit := ⟨B₆.gates,wA⟩
  refine ⟨A, ?_, ?_, r₆.1.1, ?_, ?_, ?_⟩
  · intro a ha
    simpa using B₆.hMono a ha
  · exact B₆.hRB
  · have hh : tailDepth+1+1 ≤ 1024*d := by dsimp [tailDepth,L]; omega
    exact r₆.2.trans hh
  · rw [pairCount] at h₂
    have hSize : B₆.gates.length ≤
        4+4*k+3*S.card+blocks k d*2^d*d+(9*X.card*k)*(blocks k d+3) := by omega
    exact (Nat.mul_le_mul_right d hSize).trans (sizeBudget k d X.card S.card hlo hX hcard)
  · intro M
    change B₆.val (literals M) wA = true ↔
      ∃ x : Word k, (∀ i, M i (x i) = true) ∧ boundaryWord N g hole x
    exact (r₆.1.2 M).trans (by simpa only [joinProp, Bool.true_eq, ite_true,
      Bool.false_eq_true, ite_false] using (hMeaning M).symm)

