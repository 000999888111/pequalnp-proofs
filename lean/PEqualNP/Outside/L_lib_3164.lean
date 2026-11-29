import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_lib_3164

private abbrev Proper {n r : Nat} (G : SimpleGraph (Fin n)) (x : Fin n → Fin r) :=
  ∀ u v, G.Adj u v → x u ≠ x v

private abbrev Accepts {n : Nat} (q : Nat) (G : SimpleGraph (Fin n))
    {h : Nat} (J : SimpleGraph (Fin n ⊕ Fin h)) :=
  ∃ f : Fin n ⊕ Fin h → Fin q,
    (∀ u v, J.Adj u v → f u ≠ f v) ∧
    ∀ u v, G.Adj u v → f (Sum.inl u) ≠ f (Sum.inl v)

private abbrev Width {n h : Nat} (J : SimpleGraph (Fin n ⊕ Fin h)) (d : Nat) :=
  ∃ S : Finset (Fin n ⊕ Fin h), S.card ≤ d ∧
    ∀ u v, J.Adj u v → u ∈ S ∨ v ∈ S

private noncomputable def rankIn {α : Type} (S : Finset α) :
    {a // a ∈ S} ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (by simp)

private theorem covered {n r q h : Nat} (hr : 2 ≤ r) (hrq : r ≤ q)
    {G : SimpleGraph (Fin n)} {x : Fin n → Fin r} (hx : Proper G x)
    {J : SimpleGraph (Fin n ⊕ Fin h)} (hw : Width J (q-r)) : Accepts q G J := by
  classical
  obtain ⟨S, hS, hs⟩ := hw
  let base : Fin n ⊕ Fin h → Fin r := Sum.elim x (fun _ => ⟨0, by omega⟩)
  let f : Fin n ⊕ Fin h → Fin q := fun u =>
    if hu : u ∈ S then
      ⟨r + (rankIn S ⟨u, hu⟩).val, by
        have := (rankIn S ⟨u, hu⟩).isLt
        omega⟩
    else Fin.castLE hrq (base u)
  have separate (u v : Fin n ⊕ Fin h) (hne : u ≠ v)
      (hh : u ∈ S ∨ v ∈ S ∨ base u ≠ base v) : f u ≠ f v := by
    intro he
    have he := congrArg Fin.val he
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [f, dif_pos hu, dif_pos hv] at he
      have he' : (rankIn S ⟨u, hu⟩).val = (rankIn S ⟨v, hv⟩).val := by omega
      exact hne (congrArg Subtype.val ((rankIn S).injective (Fin.ext he')))
    · simp only [f, dif_pos hu, dif_neg hv, Fin.val_castLE] at he
      have := (base v).isLt
      omega
    · simp only [f, dif_neg hu, dif_pos hv, Fin.val_castLE] at he
      have := (base u).isLt
      omega
    · simp only [f, dif_neg hu, dif_neg hv, Fin.val_castLE] at he
      exact (hh.resolve_left hu |>.resolve_left hv) (Fin.ext he)
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    exact separate u v huv.ne ((hs u v huv).imp_right Or.inl)
  · intro u v huv
    exact separate _ _ (fun h => huv.ne (Sum.inl.inj h)) (Or.inr (Or.inr (hx u v huv)))

private def starQuery {n k : Nat} (c : Fin n) (select : Fin n → Prop) :
    SimpleGraph (Fin n ⊕ Fin k) where
  Adj
    | .inl u, .inl v => u ≠ v ∧ (u = c ∧ select v ∨ v = c ∧ select u)
    | .inr u, .inr v => u ≠ v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact ⟨h.1.symm, h.2.symm⟩
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    intro u h
    cases u
    · exact h.1 rfl
    · exact h rfl⟩

private theorem starWidth {n k : Nat} (c : Fin n) (select : Fin n → Prop) :
    Width (starQuery (k := k) c select) (k+1) := by
  classical
  let R : Finset (Fin n ⊕ Fin k) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hm (i : Fin k) : Sum.inr i ∈ R := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  refine ⟨insert (Sum.inl c) R, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp [R])
  · intro u v h
    cases u with
    | inr u => exact Or.inl (Finset.mem_insert_of_mem (hm u))
    | inl u =>
      cases v with
      | inr v => exact Or.inr (Finset.mem_insert_of_mem (hm v))
      | inl v =>
        rcases h.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr (Finset.mem_insert_self _ _)

private theorem starAccepts {n r q : Nat} (hrq : r ≤ q)
    {G : SimpleGraph (Fin n)} {x : Fin n → Fin r} (hx : Proper G x)
    (uniq : ∀ y : Fin n → Fin r, Proper G y → ∀ u v, y u = y v ↔ x u = x v)
    (c : Fin n) (select : Fin n → Prop) (hc : ¬ select c) :
    Accepts q G (starQuery (k := q-r) c select) ↔ ∀ v, select v → x c ≠ x v := by
  classical
  constructor
  · rintro ⟨f, hf, hg⟩
    let spare : Fin (q-r) → Fin q := fun j => f (Sum.inr j)
    have hinj : Function.Injective spare := by
      intro i j hij
      by_contra h
      exact hf (Sum.inr i) (Sum.inr j) h hij
    let R := Finset.univ.image spare
    let C : Finset (Fin q) := Finset.univ \ R
    have hR : R.card = q-r := by
      simp [R, Finset.card_image_of_injective _ hinj]
    have hC : C.card = r := by
      dsimp [C]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hR]
      omega
    have hm (u : Fin n) : f (Sum.inl u) ∈ C := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      exact hf (Sum.inl u) (Sum.inr j) trivial hj.symm
    let e := (rankIn C).trans (finCongr hC)
    let y : Fin n → Fin r := fun u => e ⟨f (Sum.inl u), hm u⟩
    have hy (u v : Fin n) : y u = y v ↔ f (Sum.inl u) = f (Sum.inl v) := by
      change e _ = e _ ↔ _
      rw [e.injective.eq_iff, Subtype.mk.injEq]
    have hp : Proper G y := fun u v h he => hg u v h ((hy u v).mp he)
    intro v hv he
    have hcv : c ≠ v := fun h => hc (h ▸ hv)
    exact hf (Sum.inl c) (Sum.inl v) ⟨hcv, Or.inl ⟨rfl, hv⟩⟩
      ((hy c v).mp ((uniq y hp c v).mpr he))
  · intro hs
    let f : Fin n ⊕ Fin (q-r) → Fin q := Sum.elim (Fin.castLE hrq ∘ x)
      (fun j => ⟨r+j.val, by have := j.isLt; omega⟩)
    have hlo (u : Fin n) : (f (Sum.inl u)).val < r := (x u).isLt
    have hhi (j : Fin (q-r)) : r ≤ (f (Sum.inr j)).val := by
      change r ≤ r + j.val
      omega
    have hl (u v : Fin n) (h : x u ≠ x v) : f (Sum.inl u) ≠ f (Sum.inl v) := by
      intro he
      exact h (Fin.ext (congrArg (fun a : Fin q => a.val) he))
    have hd (u : Fin n) (j : Fin (q-r)) : f (Sum.inl u) ≠ f (Sum.inr j) := by
      intro he
      exact (Nat.not_le_of_lt (hlo u)) (he ▸ hhi j)
    refine ⟨f, ?_, fun u v h => hl u v (hx u v h)⟩
    intro u v h
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        rcases h.2 with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
        · exact hl _ _ (hs _ hv)
        · exact hl _ _ (hs _ hu).symm
      | inr v => exact hd u v
    | inr u =>
      cases v with
      | inl v => exact (hd v u).symm
      | inr v =>
        intro he
        have he' : r + u.val = r + v.val := congrArg Fin.val he
        exact h (Fin.ext (by omega))

private def signature {n r : Nat} (x : Fin n → Fin r) (i : Nat) (a : Fin r) :
    Finset (Fin n) :=
  Finset.univ.filter (fun u => u.val < i ∧ x u = a)

private theorem memSignature {n r i : Nat} {x : Fin n → Fin r} {a : Fin r} {u : Fin n} :
    u ∈ signature x i a ↔ u.val < i ∧ x u = a := by
  simp [signature]

private def classes {n r : Nat} (x : Fin n → Fin r) (i : Nat) : Finset (Finset (Fin n)) :=
  (Finset.univ.image (signature x i)).erase ∅

private theorem memClasses {n r i : Nat} {x : Fin n → Fin r} {s : Finset (Fin n)} :
    s ∈ classes x i ↔ ∃ u : Fin n, u.val < i ∧ signature x i (x u) = s := by
  simp only [classes, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, a, rfl⟩
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨hi, he⟩ := memSignature.mp hu
    exact ⟨u, hi, by rw [he]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨u, memSignature.mpr ⟨hu, rfl⟩⟩, x u, rfl⟩

private theorem sameClasses {n r i : Nat} {x y : Fin n → Fin r}
    (h : ∀ u v : Fin n, u.val < i → v.val < i → (x u = x v ↔ y u = y v)) :
    classes x i = classes y i := by
  have hs (u : Fin n) (hu : u.val < i) : signature x i (x u) = signature y i (y u) := by
    ext v
    simp only [memSignature]
    exact and_congr_right (fun hv => h v u hv hu)
  ext s
  simp only [memClasses]
  constructor <;> rintro ⟨u, hu, hsu⟩
  · exact ⟨u, hu, (hs u hu).symm.trans hsu⟩
  · exact ⟨u, hu, (hs u hu).trans hsu⟩

private theorem cardClasses {n r i : Nat} (x : Fin n → Fin r) : (classes x i).card ≤ r := by
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (Finset.card_image_le.trans (by simp))

private theorem missingClass {n r i : Nat} {x : Fin n → Fin r} {a : Fin r}
    (h : signature x i a ∉ classes x i) : (classes x i).card < r := by
  classical
  let S := Finset.univ.image (signature x i)
  have hm : signature x i a ∈ S := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have he : signature x i a = ∅ := by
    by_contra hne
    exact h (Finset.mem_erase.mpr ⟨hne, hm⟩)
  have h0 : ∅ ∈ S := he ▸ hm
  have hs : S.card ≤ r := Finset.card_image_le.trans (by simp)
  have hz : (classes x i).card + 1 = S.card := Finset.card_erase_add_one h0
  omega

-- Reserve zero for a class with no earlier vertex whenever such a class is possible.
private noncomputable def code {n : Nat} (r : Nat) (C : Finset (Finset (Fin n)))
    (s : Finset (Fin n)) : Nat :=
  if h : s ∈ C then (rankIn C ⟨s, h⟩).val + (if C.card < r then 1 else 0) else 0

private theorem codeBound {n r : Nat} (hr : 2 ≤ r) {C : Finset (Finset (Fin n))}
    (hC : C.card ≤ r) (s : Finset (Fin n)) : code r C s < r := by
  unfold code
  split
  next h =>
    have := (rankIn C ⟨s, h⟩).isLt
    split <;> omega
  next => omega

private theorem sameSignature {n r i : Nat} {x y : Fin n → Fin r} (c : Fin n)
    (hC : classes x i = classes y i)
    (h : code r (classes x i) (signature x i (x c)) =
      code r (classes y i) (signature y i (y c))) :
    signature x i (x c) = signature y i (y c) := by
  let s := signature x i (x c)
  let t := signature y i (y c)
  change code r (classes x i) s = code r (classes y i) t at h
  change s = t
  have empty_of_missing (z : Fin n → Fin r) (a : Fin r)
      (hz : signature z i a ∉ classes z i) : signature z i a = ∅ := by
    by_contra he
    exact hz (Finset.mem_erase.mpr ⟨he, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  rw [← hC] at h
  by_cases hs : s ∈ classes x i <;> by_cases ht : t ∈ classes x i
  · simp only [code, dif_pos hs, dif_pos ht] at h
    exact congrArg Subtype.val ((rankIn _).injective (Fin.ext (Nat.add_right_cancel h)))
  · have ht' : t ∉ classes y i := hC ▸ ht
    have hlt : (classes x i).card < r := hC.symm ▸ missingClass ht'
    simp [code, hs, ht, hlt] at h
  · have hlt : (classes x i).card < r := missingClass hs
    simp [code, hs, ht, hlt] at h
  · exact (empty_of_missing x (x c) hs).trans (empty_of_missing y (y c) (hC ▸ ht)).symm

private noncomputable def selected {n : Nat} (r : Nat) (C : Finset (Finset (Fin n)))
    (j : Nat) (v : Fin n) : Prop :=
  ∃ s ∈ C, v ∈ s ∧ (code r C s).testBit j = true

private theorem selectedEarlier {n r i j : Nat} {x : Fin n → Fin r} {v : Fin n}
    (h : selected r (classes x i) j v) : v.val < i := by
  obtain ⟨s, hs, hv, _⟩ := h
  obtain ⟨u, _, rfl⟩ := memClasses.mp hs
  exact (memSignature.mp hv).1

private theorem selectedHit {n r j : Nat} (x : Fin n → Fin r) (c : Fin n) :
    (∃ v, selected r (classes x c.val) j v ∧ x c = x v) ↔
    (code r (classes x c.val) (signature x c.val (x c))).testBit j = true := by
  constructor
  · rintro ⟨v, ⟨s, hs, hv, hb⟩, he⟩
    obtain ⟨u, _, rfl⟩ := memClasses.mp hs
    have he' := (memSignature.mp hv).2
    simpa only [← he', ← he] using hb
  · intro hb
    let s := signature x c.val (x c)
    change (code r (classes x c.val) s).testBit j = true at hb
    have hs : s ∈ classes x c.val := by
      by_contra hn
      simp [code, hn] at hb
    obtain ⟨v, hv, he⟩ := memClasses.mp hs
    have hv' : v ∈ s := he ▸ memSignature.mpr ⟨hv, rfl⟩
    exact ⟨v, ⟨s, hs, hv', hb⟩, (memSignature.mp hv').2.symm⟩

private def digits (r : Nat) : Nat := 1 + Nat.log2 (r-1)

private theorem digitsPos (r : Nat) : 0 < digits r := by
  unfold digits
  omega

private theorem digitsEnough {r : Nat} (hr : 2 ≤ r) : r ≤ 2 ^ digits r := by
  have h : r-1 < 2 ^ digits r := by
    simpa [digits, Nat.add_comm] using Nat.lt_log2_self (n := r-1)
  omega

private def turn {n r : Nat} (p : Fin (n * digits r)) : Fin n :=
  ⟨p.val / digits r, (Nat.div_lt_iff_lt_mul (digitsPos r)).mpr p.isLt⟩

private noncomputable def referenceQuery {n r : Nat} (k : Nat) (x : Fin n → Fin r)
    (p : Fin (n * digits r)) : SimpleGraph (Fin n ⊕ Fin k) :=
  starQuery (turn p) (selected r (classes x (turn p).val) (p.val % digits r))

private noncomputable def trace {n r : Nat} (x : Fin n → Fin r) (p : Fin (n * digits r)) : Bool :=
  let c := turn p
  !((code r (classes x c.val) (signature x c.val (x c))).testBit (p.val % digits r))

private theorem referenceAnswer {n r q : Nat} (hrq : r ≤ q)
    {G : SimpleGraph (Fin n)} {x : Fin n → Fin r} (hx : Proper G x)
    (uniq : ∀ y : Fin n → Fin r, Proper G y → ∀ u v, y u = y v ↔ x u = x v)
    (p : Fin (n * digits r)) :
    trace x p = true ↔ Accepts q G (referenceQuery (q-r) x p) := by
  let c := turn p
  let j := p.val % digits r
  let sel := selected r (classes x c.val) j
  have hc : ¬ sel c := fun h => (Nat.lt_irrefl _) (selectedEarlier h)
  rw [referenceQuery, starAccepts hrq hx uniq c sel hc]
  have hh := selectedHit (j := j) x c
  change (!((code r (classes x c.val) (signature x c.val (x c))).testBit j)) = true ↔ _
  constructor
  · intro hb v hv he
    have hbit := hh.mp ⟨v, hv, he⟩
    simp [hbit] at hb
  · intro h
    cases hb : (code r (classes x c.val) (signature x c.val (x c))).testBit j with
    | false => rfl
    | true =>
      obtain ⟨v, hv, he⟩ := hh.mpr hb
      exact (h v hv he).elim

private theorem partitionFromPrefix {n r : Nat} (hr : 2 ≤ r) {x y : Fin n → Fin r}
    (i : Nat) (h : ∀ p : Fin (n * digits r), p.val < i * digits r → trace x p = trace y p) :
    ∀ u v : Fin n, u.val < i → v.val < i → (x u = x v ↔ y u = y v) := by
  induction i with
  | zero => intro u v hu; omega
  | succ i ih =>
    have step (j : Nat) (hj : j < digits r) : i * digits r + j < (i+1) * digits r := by
      rw [Nat.succ_mul]
      omega
    have prev := ih (fun p hp => h p (hp.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ i))))
    have equalClass := sameClasses prev
    have cross (c u : Fin n) (hc : c.val = i) (hu : u.val < i) :
        x c = x u ↔ y c = y u := by
      have hi : i+1 ≤ n := by have := c.isLt; omega
      have hs : signature x i (x c) = signature y i (y c) := by
        apply sameSignature c equalClass
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < digits r
        · let p : Fin (n * digits r) :=
            ⟨i * digits r + j, (step j hj).trans_le (Nat.mul_le_mul_right _ hi)⟩
          have ht : turn p = c := by
            apply Fin.ext
            change (i * digits r + j) / digits r = c.val
            rw [Nat.mul_comm i, Nat.mul_add_div (digitsPos r), Nat.div_eq_of_lt hj,
              Nat.add_zero, hc]
          have hm : p.val % digits r = j := Nat.mul_add_mod_of_lt hj
          have he := h p (step j hj)
          simpa only [trace, ht, hc, hm, Bool.not_inj_iff] using he
        · have hb : r ≤ 2 ^ j := (digitsEnough hr).trans
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
          rw [Nat.testBit_lt_two_pow ((codeBound hr (cardClasses x) _).trans_le hb),
            Nat.testBit_lt_two_pow ((codeBound hr (cardClasses y) _).trans_le hb)]
      have he : u ∈ signature x i (x c) ↔ u ∈ signature y i (y c) := by rw [hs]
      simp only [memSignature, hu, true_and] at he
      exact ⟨fun e => (he.mp e.symm).symm, fun e => (he.mpr e.symm).symm⟩
    intro u v hu hv
    by_cases hu' : u.val < i <;> by_cases hv' : v.val < i
    · exact prev u v hu' hv'
    · have he := cross v u (by omega) hu'
      exact ⟨fun e => (he.mp e.symm).symm, fun e => (he.mpr e.symm).symm⟩
    · exact cross u v (by omega) hv'
    · have he : u = v := Fin.ext (by omega)
      subst v
      simp

private def matchesTrace {n r : Nat} (x : Fin n → Fin r) (a : List Bool) : Prop :=
  ∀ p : Fin (n * digits r), p.val < a.length → a[p.val]? = some (trace x p)

-- Any coloring consistent with the earlier answers supplies the same next query.
private noncomputable def askGraph (n r k : Nat) (a : List Bool) : SimpleGraph (Fin n ⊕ Fin k) := by
  classical
  exact if h : a.length < n * digits r then
    if he : ∃ y : Fin n → Fin r, matchesTrace y a then
      referenceQuery k (Classical.choose he) ⟨a.length, h⟩
    else ⊥
  else ⊥

private noncomputable def readGraph (n r : Nat) (a : List Bool) (u v : Fin n) : Bool := by
  classical
  exact if h : ∃ y : Fin n → Fin r, matchesTrace y a then
    decide ((Classical.choose h) u = (Classical.choose h) v)
  else false

private theorem askWidth (n r k : Nat) (a : List Bool) : Width (askGraph n r k a) (k+1) := by
  have botWidth : Width (⊥ : SimpleGraph (Fin n ⊕ Fin k)) (k+1) :=
    ⟨∅, by simp, fun _ _ h => ((SimpleGraph.bot_adj _ _).mp h).elim⟩
  unfold askGraph
  split
  · split
    · exact starWidth _ _
    · exact botWidth
  · exact botWidth

private theorem askAgrees {n r : Nat} (hr : 2 ≤ r) (k : Nat) {x : Fin n → Fin r}
    (p : Fin (n * digits r)) (a : List Bool) (ha : a.length = p.val) (hx : matchesTrace x a) :
    askGraph n r k a = referenceQuery k x p := by
  have hlen : a.length < n * digits r := ha ▸ p.isLt
  have he : ∃ y : Fin n → Fin r, matchesTrace y a := ⟨x, hx⟩
  let y := Classical.choose he
  have hy : matchesTrace y a := Classical.choose_spec he
  have hp : (⟨a.length, hlen⟩ : Fin (n * digits r)) = p := Fin.ext ha
  have agree : ∀ j : Fin (n * digits r), j.val < (turn p).val * digits r →
      trace y j = trace x j := by
    intro j hj
    have hj' : j.val < a.length := by
      rw [ha]
      exact hj.trans_le (Nat.div_mul_le_self _ _)
    exact Option.some.inj ((hy j hj').symm.trans (hx j hj'))
  have hC := sameClasses (partitionFromPrefix hr (turn p).val agree)
  simp only [askGraph, dif_pos hlen, dif_pos he, hp]
  change referenceQuery k y p = referenceQuery k x p
  unfold referenceQuery
  rw [hC]

private theorem recovery {n r q : Nat} (hr : 2 ≤ r) (hrq : r ≤ q)
    {G : SimpleGraph (Fin n)} {x : Fin n → Fin r} (hx : Proper G x)
    (uniq : ∀ y : Fin n → Fin r, Proper G y → ∀ u v, y u = y v ↔ x u = x v)
    (bits : Fin (n * digits r) → Bool)
    (answers : ∀ p, bits p = true ↔ Accepts q G
      (askGraph n r (q-r) ((List.ofFn bits).take p.val))) :
    readGraph n r (List.ofFn bits) = (fun u v => decide (x u = x v)) := by
  have getBit (p : Fin (n * digits r)) : (List.ofFn bits)[p.val]? = some (bits p) := by
    simp [List.getElem?_ofFn, p.isLt]
  have response (m : Nat) (p : Fin (n * digits r)) (hm : p.val = m) : bits p = trace x p := by
    induction m using Nat.strong_induction_on generalizing p with
    | ind m ih =>
      let a := (List.ofFn bits).take p.val
      have ha : a.length = p.val := by
        simp [a, Nat.min_eq_left (Nat.le_of_lt p.isLt)]
      have hmatch : matchesTrace x a := by
        intro j hj
        rw [ha] at hj
        rw [List.getElem?_take_of_lt hj, getBit, ih j.val (hm ▸ hj) j rfl]
      have hq := askAgrees hr (q-r) p a ha hmatch
      apply Bool.eq_iff_iff.mpr
      have ans := answers p
      change (bits p = true ↔ Accepts q G (askGraph n r (q-r) a)) at ans
      rw [hq] at ans
      exact ans.trans (referenceAnswer hrq hx uniq p).symm
  have hmatch : matchesTrace x (List.ofFn bits) := by
    intro p _
    rw [getBit, response p.val p rfl]
  have he : ∃ y : Fin n → Fin r, matchesTrace y (List.ofFn bits) := ⟨x, hmatch⟩
  have hy := Classical.choose_spec he
  have hp : ∀ j : Fin (n * digits r), j.val < n * digits r →
      trace (Classical.choose he) j = trace x j := by
    intro j hj
    have hj' : j.val < (List.ofFn bits).length := by simpa using hj
    exact Option.some.inj ((hy j hj').symm.trans (hmatch j hj'))
  funext u v
  simp only [readGraph, dif_pos he]
  exact decide_eq_decide.mpr (partitionFromPrefix hr n hp u v u.isLt v.isLt)

end PEqualNP.Outside.L_lib_3164

theorem PEqualNP.Outside.L_lib_3164 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n r q : Nat, 2 ≤ r → r ≤ q →
  let V := Fin n
  let proper := fun (G : SimpleGraph V) (x : V → Fin r) =>
    ∀ u v, G.Adj u v → x u ≠ x v
  let accepts := fun {h : Nat} (G : SimpleGraph V) (J : SimpleGraph (V ⊕ Fin h)) =>
    ∃ f : (V ⊕ Fin h) → Fin q,
      (∀ u v, J.Adj u v → f u ≠ f v) ∧
      ∀ u v, G.Adj u v → f (Sum.inl u) ≠ f (Sum.inl v)
  let width := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (d : Nat) =>
    ∃ S : Finset (V ⊕ Fin h), S.card ≤ d ∧
      ∀ u v, J.Adj u v → u ∈ S ∨ v ∈ S
  let k := q-r
  let L := n*(1+Nat.log2 (r-1))
  (∀ (G : SimpleGraph V), (∃ x, proper G x) →
    ∀ h (J : SimpleGraph (V ⊕ Fin h)), width J k → accepts G J) ∧
  (∃ (ask : List Bool → SimpleGraph (V ⊕ Fin k)) (read : List Bool → V → V → Bool),
    (∀ a, width (ask a) (k+1)) ∧
    ∀ (G : SimpleGraph V) (x : V → Fin r), Function.Surjective x → proper G x →
      (∀ y, proper G y → ∀ u v, y u = y v ↔ x u = x v) →
      ∀ bits : Fin L → Bool,
        (∀ i, bits i = true ↔ accepts G (ask ((List.ofFn bits).take i.val))) →
        read (List.ofFn bits) = (fun u v => decide (x u = x v))) := by
  intro n r q hr hrq
  dsimp only
  constructor
  · intro G hx h J hw
    obtain ⟨x, hx⟩ := hx
    exact PEqualNP.Outside.L_lib_3164.covered hr hrq hx hw
  · refine ⟨PEqualNP.Outside.L_lib_3164.askGraph n r (q-r),
      PEqualNP.Outside.L_lib_3164.readGraph n r,
      PEqualNP.Outside.L_lib_3164.askWidth n r (q-r), ?_⟩
    intro G x _ hx uniq bits answers
    refine (PEqualNP.Outside.L_lib_3164.recovery hr hrq hx uniq bits answers).trans ?_
    funext u v
    exact decide_eq_decide.mpr Iff.rfl
