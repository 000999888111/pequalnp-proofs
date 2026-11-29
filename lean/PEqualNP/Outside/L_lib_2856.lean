import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2856_aux

def chainWord (d : Nat) (a : Fin d) (r : Fin (d - 2)) : Fin 3 :=
  if r.val + 1 < a.val then 2 else if r.val + 1 = a.val then 1 else 0

def step (a b : Fin 3) : Prop :=
  (a = 2 ∧ (b = 2 ∨ b = 1)) ∨ ((a = 0 ∨ a = 1) ∧ b = 0)

theorem chain_steps (d : Nat) (a : Fin d) {r s : Fin (d - 2)}
    (h : r.val + 1 = s.val) : step (chainWord d a r) (chainWord d a s) := by
  unfold step
  by_cases hr : r.val + 1 < a.val
  · left
    refine ⟨by simp only [chainWord, if_pos hr], ?_⟩
    by_cases hs : s.val + 1 < a.val
    · left
      simp only [chainWord, if_pos hs]
    · right
      have he : s.val + 1 = a.val := by omega
      simp only [chainWord, if_neg hs, if_pos he]
  · right
    have hs : ¬ s.val + 1 < a.val := by omega
    have hse : s.val + 1 ≠ a.val := by omega
    refine ⟨?_, by simp only [chainWord, if_neg hs, if_neg hse]⟩
    by_cases he : r.val + 1 = a.val
    · right
      simp only [chainWord, if_neg hr, if_pos he]
    · left
      simp only [chainWord, if_neg hr, if_neg he]

theorem chain_decode (d : Nat) (hd : 2 < d) (w : Fin (d - 2) → Fin 3)
    (hw : ∀ r s, r.val + 1 = s.val → step (w r) (w s)) :
    ∃ a : Fin d, chainWord d a = w := by
  have forward (P : Fin (d - 2) → Prop)
      (advance : ∀ x y, P x → step (w x) (w y) → P y)
      (i j : Fin (d - 2)) (hij : i.val ≤ j.val) (hi : P i) :
      P j := by
    have reach : ∀ n (hn : n < d - 2), i.val ≤ n → P ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn hin
        have e : i = (⟨0, hn⟩ : Fin (d - 2)) := Fin.ext (Nat.eq_zero_of_le_zero hin)
        rw [← e]
        exact hi
      | succ n ih =>
        intro hn hin
        by_cases he : i.val = n + 1
        · have e : i = (⟨n + 1, hn⟩ : Fin (d - 2)) := Fin.ext he
          rw [← e]
          exact hi
        · have hp : n < d - 2 := by omega
          exact advance _ _ (ih hp (by omega)) (hw ⟨n, hp⟩ ⟨n + 1, hn⟩ rfl)
    exact reach j.val j.isLt hij
  have next_zero {x y : Fin 3} (hx : x ≠ 2) (hxy : step x y) : y = 0 := by
    unfold step at hxy
    rcases hxy with h | h
    · exact (hx h.1).elim
    · exact h.2
  have zero_forward : ∀ x y : Fin (d - 2), w x = 0 → step (w x) (w y) → w y = 0 := by
    intro x y hx hxy
    exact next_zero (fun h => (by decide : (0 : Fin 3) ≠ 2) (hx.symm.trans h)) hxy
  have zero_after (i j : Fin (d - 2)) (hij : i.val < j.val) (hi : w i ≠ 2) :
      w j = 0 := by
    have hj := j.isLt
    let s : Fin (d - 2) := ⟨i.val + 1, by omega⟩
    have hs : s.val ≤ j.val := by
      change i.val + 1 ≤ j.val
      omega
    exact forward (fun x => w x = 0) zero_forward s j hs (next_zero hi (hw i s rfl))
  by_cases hm : ∃ i : Fin (d - 2), w i = 1
  · obtain ⟨i, hi⟩ := hm
    have hib := i.isLt
    refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
    funext r
    change (if r.val + 1 < i.val + 1 then 2
      else if r.val + 1 = i.val + 1 then 1 else 0) = w r
    by_cases hr : r.val < i.val
    · have ht : r.val + 1 < i.val + 1 := by omega
      rw [if_pos ht]
      symm
      by_contra hn
      have hz := zero_after r i hr hn
      exact (by decide : (1 : Fin 3) ≠ 0) (hi.symm.trans hz)
    · have ht : ¬ r.val + 1 < i.val + 1 := by omega
      rw [if_neg ht]
      by_cases he : r.val = i.val
      · have hre : r = i := Fin.ext he
        have hs : r.val + 1 = i.val + 1 := by omega
        rw [if_pos hs, hre, hi]
      · have hs : r.val + 1 ≠ i.val + 1 := by omega
        rw [if_neg hs]
        exact (zero_after i r (by omega)
          (fun h => (by decide : (1 : Fin 3) ≠ 2) (hi.symm.trans h))).symm
  · let z : Fin (d - 2) := ⟨0, by omega⟩
    by_cases hz : w z = 2
    · have two_forward (i j : Fin (d - 2)) (hi : w i = 2)
          (hij : step (w i) (w j)) : w j = 2 := by
        unfold step at hij
        rcases hij with h | h
        · rcases h.2 with h2 | h1
          · exact h2
          · exact (hm ⟨j, h1⟩).elim
        · rcases h.1 with h0 | h1
          · exact ((by decide : (2 : Fin 3) ≠ 0) (hi.symm.trans h0)).elim
          · exact (hm ⟨i, h1⟩).elim
      have all_two : ∀ r : Fin (d - 2), w r = 2 := by
        intro r
        exact forward (fun x => w x = 2) two_forward z r (Nat.zero_le _) hz
      refine ⟨⟨d - 1, by omega⟩, ?_⟩
      funext r
      have hr := r.isLt
      have ht : r.val + 1 < d - 1 := by omega
      change (if r.val + 1 < d - 1 then 2
        else if r.val + 1 = d - 1 then 1 else 0) = w r
      rw [if_pos ht, all_two r]
    · have hzero : w z = 0 := by
        have hlt := (w z).isLt
        have h1 : (w z).val ≠ 1 := fun h => hm ⟨z, Fin.ext h⟩
        have h2 : (w z).val ≠ 2 := fun h => hz (Fin.ext h)
        apply Fin.ext
        change (w z).val = 0
        omega
      refine ⟨⟨0, by omega⟩, ?_⟩
      funext r
      have hl : ¬ r.val + 1 < 0 := by omega
      have he : r.val + 1 ≠ 0 := by omega
      change (if r.val + 1 < 0 then 2
        else if r.val + 1 = 0 then 1 else 0) = w r
      rw [if_neg hl, if_neg he]
      exact (forward (fun x => w x = 0) zero_forward z r (Nat.zero_le _) hzero).symm

open scoped BigOperators

def Small {h : Nat} (d : Fin h → Nat) := {i : Fin h // d i ≤ 2}

def Site {h : Nat} (d : Fin h → Nat) :=
  Fin (∑ i : Fin h, (d i - 2)) ⊕ Small d

private noncomputable def chainIndexEquiv {h : Nat} (d : Fin h → Nat) :
    (Σ i : Fin h, Fin (d i - 2)) ≃ Fin (∑ i : Fin h, (d i - 2)) := by
  classical
  let e := Fintype.equivFin (Σ i : Fin h, Fin (d i - 2))
  have hc : Fintype.card (Σ i : Fin h, Fin (d i - 2)) =
      ∑ i : Fin h, (d i - 2) := by
    simp [Fintype.card_sigma]
  exact e.trans
    { toFun := Fin.cast hc
      invFun := Fin.cast hc.symm
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }

noncomputable def coord {h : Nat} (d : Fin h → Nat) (i : Fin h)
    (r : Fin (d i - 2)) : Site d :=
  .inl (chainIndexEquiv d ⟨i, r⟩)

noncomputable def enc {h : Nat} (d : Fin h → Nat) (y : ∀ i, Fin (d i)) :
    Site d → Fin 3
  | .inl k =>
    let p := (chainIndexEquiv d).symm k
    chainWord (d p.1) (y p.1) p.2
  | .inr j =>
    ⟨(y j.val).val, by
      have hy := (y j.val).isLt
      have hj := j.property
      omega⟩

theorem enc_coord {h : Nat} (d : Fin h → Nat) (y : ∀ i, Fin (d i))
    (i : Fin h) (r : Fin (d i - 2)) :
    enc d y (coord d i r) = chainWord (d i) (y i) r := by
  change (let p := (chainIndexEquiv d).symm (chainIndexEquiv d ⟨i, r⟩)
          chainWord (d p.1) (y p.1) p.2) = _
  rw [Equiv.symm_apply_apply]

theorem enc_small {h : Nat} (d : Fin h → Nat) (y : ∀ i, Fin (d i))
    (j : Small d) : (enc d y (.inr j)).val = (y j.val).val :=
  rfl

theorem decode {h : Nat} (d : Fin h → Nat) (z : Site d → Fin 3)
    (small : ∀ j : Small d, (z (.inr j)).val < d j.val)
    (steps : ∀ i r s, r.val + 1 = s.val → step (z (coord d i r)) (z (coord d i s))) :
    ∃ y : ∀ i, Fin (d i), enc d y = z := by
  classical
  have localDecode (i : Fin h) : ∃ a : Fin (d i),
      (∀ hi : d i ≤ 2, a.val = (z (.inr ⟨i, hi⟩)).val) ∧
      (∀ r : Fin (d i - 2), chainWord (d i) a r = z (coord d i r)) := by
    by_cases hi : d i ≤ 2
    · let j : Small d := ⟨i, hi⟩
      refine ⟨⟨(z (.inr j)).val, small j⟩, ?_, ?_⟩
      · intro hi'
        rfl
      · intro r
        have hr := r.isLt
        omega
    · have hd : 2 < d i := by omega
      obtain ⟨a, ha⟩ := chain_decode (d i) hd (fun r => z (coord d i r)) (steps i)
      refine ⟨a, ?_, ?_⟩
      · intro hi'
        exact (hi hi').elim
      · intro r
        exact congrFun ha r
  choose y hy using localDecode
  refine ⟨y, ?_⟩
  funext site
  rcases site with k | j
  · obtain ⟨⟨i, r⟩, hk⟩ := (chainIndexEquiv d).surjective k
    have hs : coord d i r = Sum.inl k := congrArg Sum.inl hk
    rw [← hs, enc_coord]
    exact (hy i).2 r
  · apply Fin.ext
    rw [enc_small]
    exact (hy j.val).1 j.property

def detect (d : Nat) (hd : 2 < d) (a : Fin d) : Fin (d - 2) × Fin 3 :=
  if hzero : a.val = 0 then
    (⟨0, by omega⟩, 0)
  else if hlast : a.val = d - 1 then
    (⟨d - 3, by omega⟩, 2)
  else
    (⟨a.val - 1, by
      have ha : a.val < d := a.isLt
      omega⟩, 1)

theorem detect_iff (d : Nat) (hd : 2 < d) (a b : Fin d) :
    chainWord d b (detect d hd a).1 = (detect d hd a).2 ↔ b = a := by
  have ha : a.val < d := a.isLt
  have hb : b.val < d := b.isLt
  have wordVal (r : Fin (d - 2)) :
      (chainWord d b r).val =
        (if r.val + 1 < b.val then 2 else if r.val + 1 = b.val then 1 else 0) := by
    by_cases hlt : r.val + 1 < b.val
    · simp only [chainWord, if_pos hlt] <;> rfl
    · by_cases heq : r.val + 1 = b.val
      · simp only [chainWord, if_neg hlt, if_pos heq] <;> rfl
      · simp only [chainWord, if_neg hlt, if_neg heq] <;> rfl
  by_cases hzero : a.val = 0
  · simp only [detect, dif_pos hzero, Fin.ext_iff, wordVal]
    change (if 1 < b.val then 2 else if 1 = b.val then 1 else 0) = 0 ↔
      b.val = a.val
    split <;> (try split) <;> omega
  · by_cases hlast : a.val = d - 1
    · simp only [detect, dif_neg hzero, dif_pos hlast, Fin.ext_iff, wordVal]
      change
        (if d - 3 + 1 < b.val then 2 else if d - 3 + 1 = b.val then 1 else 0) = 2 ↔
          b.val = a.val
      split <;> (try split) <;> omega
    · simp only [detect, dif_neg hzero, dif_neg hlast, Fin.ext_iff, wordVal]
      change
        (if a.val - 1 + 1 < b.val then 2 else if a.val - 1 + 1 = b.val then 1 else 0) = 1 ↔
          b.val = a.val
      split <;> (try split) <;> omega

private abbrev Source (v : Nat) {h : Nat} (d : Fin h → Nat) :=
  (Fin v × Nat) ⊕ ((i : Fin h) × Fin (d i))

private def sourcePort {v h : Nat} {d : Fin h → Nat} (s : Source v d) : Fin v ⊕ Fin h :=
  match s with
  | .inl a => .inl a.1
  | .inr a => .inr a.1

private def sourceValue {v h : Nat} {d : Fin h → Nat} (s : Source v d) : Nat :=
  match s with
  | .inl a => a.2
  | .inr a => a.2.val

private def sourceAt {v h : Nat} {d : Fin h → Nat} (x : Fin v → Nat)
    (y : ∀ i, Fin (d i)) (p : Fin v ⊕ Fin h) : Source v d :=
  match p with
  | .inl i => .inl (i,x i)
  | .inr i => .inr ⟨i,y i⟩

private lemma sourcePort_at {v h : Nat} {d : Fin h → Nat} (x : Fin v → Nat)
    (y : ∀ i, Fin (d i)) (p : Fin v ⊕ Fin h) : sourcePort (sourceAt x y p) = p := by
  cases p <;> rfl

private lemma sourceValue_at {v h : Nat} {d : Fin h → Nat} (x : Fin v → Nat)
    (y : ∀ i, Fin (d i)) (p : Fin v ⊕ Fin h) :
    sourceValue (sourceAt x y p) = Sum.elim x (fun i => (y i).val) p := by
  cases p <;> rfl

private noncomputable def probe {v h : Nat} (d : Fin h → Nat) (s : Source v d) : (Fin v ⊕ Site d) × Nat :=
  match s with
  | .inl a => (.inl a.1,a.2)
  | .inr ⟨i,a⟩ => if hs : d i ≤ 2 then (.inr (.inr ⟨i,hs⟩),a.val)
    else let p := detect (d i) (by omega) a
         (.inr (coord d i p.1),p.2.val)

private def val {v h : Nat} {d : Fin h → Nat} (x : Fin v → Nat) (z : Site d → Fin 3) :
    Fin v ⊕ Site d → Nat := Sum.elim x (fun j => (z j).val)

private lemma probe_at {v h : Nat} (d : Fin h → Nat) (x : Fin v → Nat)
    (y : ∀ i, Fin (d i)) (s : Source v d) :
    val x (enc d y) (probe d s).1 = (probe d s).2 ↔
      Sum.elim x (fun i => (y i).val) (sourcePort s) = sourceValue s := by
  rcases s with ⟨i,a⟩ | ⟨i,a⟩
  · rfl
  · by_cases hs : d i ≤ 2
    · simp only [probe,hs,dite_true]
      rfl
    · have hl : 2 < d i := by omega
      simp only [probe,hs,dite_false,val,Sum.elim_inr,sourcePort,sourceValue,enc_coord]
      constructor
      · intro he
        exact congrArg Fin.val ((detect_iff (d i) hl a (y i)).1 (Fin.ext he))
      · intro he
        exact congrArg Fin.val ((detect_iff (d i) hl a (y i)).2 (Fin.ext he))

private def stepNat (a b : Nat) : Prop :=
  (a = 2 ∧ (b = 2 ∨ b = 1)) ∨ ((a = 0 ∨ a = 1) ∧ b = 0)

private lemma reflectStep (a b : Fin 3) : stepNat a.val b.val ↔ step a b := by
  fin_cases a <;> fin_cases b <;> simp [stepNat,step]

private def compile {v h : Nat} (d : Fin h → Nat)
    (old : (Fin v ⊕ Fin h) → (Fin v ⊕ Fin h) → Nat → Nat → Prop)
    (a b : Fin v ⊕ Site d) (l m : Nat) : Prop :=
  (∀ (i : Fin h) (r s : Fin (d i - 2)), a = .inr (coord d i r) → b = .inr (coord d i s) →
    r.val + 1 = s.val → stepNat l m) ∧
  ∀ i j : Source v d, probe d i = (a,l) → probe d j = (b,m) →
    old (sourcePort i) (sourcePort j) (sourceValue i) (sourceValue j)

private lemma enc_inj {h : Nat} (d : Fin h → Nat) : Function.Injective (enc d) := by
  intro y z he
  funext i
  let x : Fin 0 → Nat := Fin.elim0
  let s : Source 0 d := .inr ⟨i,y i⟩
  have hy := (probe_at d x y s).2 rfl
  rw [he] at hy
  exact (Fin.ext ((probe_at d x z s).1 hy)).symm

private lemma compiled_iff {v h : Nat} (d : Fin h → Nat)
    (old : (Fin v ⊕ Fin h) → (Fin v ⊕ Fin h) → Nat → Nat → Prop)
    (x : Fin v → Nat) (z : Site d → Fin 3) :
    ((∀ j : Small d, (z (.inr j)).val < d j.val) ∧
       ∀ a b, compile d old a b (val x z a) (val x z b)) ↔
    ∃ y : ∀ i, Fin (d i), enc d y = z ∧
      ∀ a b, old a b (Sum.elim x (fun i => (y i).val) a)
        (Sum.elim x (fun i => (y i).val) b) := by
  constructor
  · rintro ⟨hs,hc⟩
    have ha (i : Fin h) (r s : Fin (d i-2)) (hr : r.val+1=s.val) :
        step (z (coord d i r)) (z (coord d i s)) :=
      (reflectStep _ _).1 ((hc (.inr (coord d i r)) (.inr (coord d i s))).1 i r s rfl rfl hr)
    obtain ⟨y,hy⟩ := decode d z hs ha
    subst z
    refine ⟨y,rfl,?_⟩
    intro a b
    let i := sourceAt x y a
    let j := sourceAt x y b
    have loi : Sum.elim x (fun i => (y i).val) (sourcePort i) = sourceValue i := by
      simp [i, sourcePort_at, sourceValue_at]
    have loj : Sum.elim x (fun i => (y i).val) (sourcePort j) = sourceValue j := by
      simp [j, sourcePort_at, sourceValue_at]
    have hi := (probe_at d x y i).2 loi
    have hj := (probe_at d x y j).2 loj
    have h := (hc (probe d i).1 (probe d j).1).2 i j (Prod.ext rfl hi.symm) (Prod.ext rfl hj.symm)
    simpa [i,j,sourcePort_at,sourceValue_at] using h
  · rintro ⟨y,rfl,hold⟩
    refine ⟨?_,?_⟩
    · intro j
      rw [enc_small]
      exact (y j.val).isLt
    · intro a b
      constructor
      · intro i r s h1 h2 hrs
        subst a
        subst b
        apply (reflectStep _ _).2
        rw [enc_coord,enc_coord]
        exact chain_steps (d i) (y i) hrs
      · intro i j hi hj
        have hi' := (probe_at d x y i).1 (by rw [hi])
        have hj' := (probe_at d x y j).1 (by rw [hj])
        exact hi' ▸ hj' ▸ hold (sourcePort i) (sourcePort j)

end PEqualNP.Outside.L_lib_2856_aux

open PEqualNP.Outside.L_lib_2856_aux in
theorem PEqualNP.Outside.L_lib_2856 : (∀ (v h : Nat) (d : Fin h → Nat),
  let t := ∑ i : Fin h, (d i - 2)
  let Small := {i : Fin h // d i ≤ 2}
  let H := Fin t ⊕ Small
  let P := Fin v ⊕ Fin h
  let Q := Fin v ⊕ H
  ∃ enc : (∀ i : Fin h, Fin (d i)) → (H → Fin 3),
    Function.Injective enc ∧
    ∀ old : P → P → Nat → Nat → Prop,
      ∃ compiled : Q → Q → Nat → Nat → Prop,
        ∀ (x : Fin v → Nat) (z : H → Fin 3),
          let val := Sum.elim x (fun j => (z j).val)
          (((∀ j : Small, (z (.inr j)).val < d j.val) ∧
            ∀ a b, compiled a b (val a) (val b)) ↔
          ∃ y : ∀ i : Fin h, Fin (d i), enc y = z ∧
            ∀ a b, old a b (Sum.elim x (fun i => (y i).val) a)
              (Sum.elim x (fun i => (y i).val) b))) := by
  intro v h d
  dsimp only
  refine ⟨enc d, enc_inj d, ?_⟩
  intro old
  exact ⟨compile d old, compiled_iff d old⟩
