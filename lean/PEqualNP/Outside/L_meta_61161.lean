import Mathlib.GroupTheory.Perm.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61161.Base

def Rook {n : Nat} (D : Finset (Fin n × Fin n)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b

def rows {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) := D.image Prod.fst

def cols {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) := D.image Prod.snd

def Off {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z.1 ∈ rows D ∧ z.2 ∈ cols D ∧ z ∉ D

def Blank {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z.1 ∉ rows D ∧ z.2 ∉ cols D

def mask {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  Off D z ∨ Blank D z

noncomputable def avoid (s k : Nat) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin s) =>
    ∀ i : Fin s, i.val < k → π i ≠ i)).card

noncomputable def raw {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π z.1 = z.2 ∧
    ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card

noncomputable def cofactor {n : Nat} (M : Nat) (D : Finset (Fin n × Fin n))
    (z : Fin n × Fin n) : Nat :=
  raw D z % M

end PEqualNP.Outside.L_meta_61161.Base

namespace PEqualNP.Outside.L_meta_61161.Grid

open Base

variable {n : Nat} {D E : Finset (Fin n × Fin n)}

theorem mem_rows {x : Fin n} : x ∈ rows D ↔ ∃ a ∈ D, a.1 = x := Finset.mem_image

theorem mem_cols {y : Fin n} : y ∈ cols D ↔ ∃ a ∈ D, a.2 = y := Finset.mem_image

theorem rows_card (hD : Rook D) : (rows D).card = D.card :=
  Finset.card_image_of_injOn (fun a ha b hb eq => hD a ha b hb (Or.inl eq))

theorem cols_card (hD : Rook D) : (cols D).card = D.card :=
  Finset.card_image_of_injOn (fun a ha b hb eq => hD a ha b hb (Or.inr eq))

theorem card_le (hD : Rook D) : D.card ≤ n := by
  simpa only [rows_card hD, Fintype.card_fin] using (rows D).card_le_univ

theorem row_of_mem {q : Fin n × Fin n} (hq : q ∈ D) : q.1 ∈ rows D :=
  mem_rows.2 ⟨q,hq,rfl⟩

theorem col_of_mem {q : Fin n × Fin n} (hq : q ∈ D) : q.2 ∈ cols D :=
  mem_cols.2 ⟨q,hq,rfl⟩

private theorem row_ne {q : Fin n × Fin n} {x : Fin n} (hD : Rook D)
    (hq : q ∈ D) (hx : q.1 = x) {p : Fin n × Fin n} (hp : p ∈ D) :
    p.1 ≠ x ↔ p ≠ q := by
  rw [ne_eq, ne_eq]
  exact not_congr ⟨fun h => hD p hp q hq (Or.inl (h.trans hx.symm)),
    fun h => (congrArg Prod.fst h).trans hx⟩

private theorem col_ne {q : Fin n × Fin n} {y : Fin n} (hD : Rook D)
    (hq : q ∈ D) (hy : q.2 = y) {p : Fin n × Fin n} (hp : p ∈ D) :
    p.2 ≠ y ↔ p ≠ q := by
  rw [ne_eq, ne_eq]
  exact not_congr ⟨fun h => hD p hp q hq (Or.inr (h.trans hy.symm)),
    fun h => (congrArg Prod.snd h).trans hy⟩

private theorem row_missing {x : Fin n} (h : x ∉ rows D) {p : Fin n × Fin n}
    (hp : p ∈ D) : p.1 ≠ x := fun he => h (mem_rows.2 ⟨p,hp,he⟩)

private theorem col_missing {y : Fin n} (h : y ∉ cols D) {p : Fin n × Fin n}
    (hp : p ∈ D) : p.2 ≠ y := fun he => h (mem_cols.2 ⟨p,hp,he⟩)

theorem off_card_ge (z : Fin n × Fin n) (h : Off D z) : 2 ≤ D.card := by
  obtain ⟨p,hp,pz⟩ := mem_rows.1 h.1
  obtain ⟨q,hq,qz⟩ := mem_cols.1 h.2.1
  have hpq : p ≠ q := by
    intro he
    have hz : p = z := Prod.ext pz ((congrArg Prod.snd he).trans qz)
    exact h.2.2 (hz ▸ hp)
  exact Finset.one_lt_card.mpr ⟨p,hp,q,hq,hpq⟩

theorem residual_card (hD : Rook D) (z : Fin n × Fin n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (D.filter fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2).card =
      if Off D z then D.card-2 else if Blank D z then D.card else D.card-1 := by
  classical
  by_cases hit : z ∈ D
  · have nooff : ¬ Off D z := fun h => h.2.2 hit
    have noblank : ¬ Blank D z := fun h => h.1 (row_of_mem hit)
    rw [if_neg nooff, if_neg noblank, ← Finset.card_erase_of_mem hit]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases ha : a ∈ D
    · simp [ha,row_ne hD hit rfl ha,col_ne hD hit rfl ha]
    · simp [ha]
  · by_cases rx : z.1 ∈ rows D <;> by_cases cy : z.2 ∈ cols D
    · obtain ⟨p,hp,pz⟩ := mem_rows.1 rx
      obtain ⟨q,hq,qz⟩ := mem_cols.1 cy
      have hpq : q ≠ p := by
        intro he
        have hz : p = z := Prod.ext pz ((congrArg Prod.snd he.symm).trans qz)
        exact hit (hz ▸ hp)
      have hof : Off D z := ⟨rx,cy,hit⟩
      have erase2 : ((D.erase p).erase q).card = D.card-2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq,hq⟩),
          Finset.card_erase_of_mem hp]
        omega
      rw [if_pos hof,← erase2]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp only [ha,true_and,and_true,row_ne hD hp pz ha,col_ne hD hq qz ha]
        exact and_comm
      · simp [ha]
    · obtain ⟨p,hp,pz⟩ := mem_rows.1 rx
      have nooff : ¬ Off D z := fun h => cy h.2.1
      have noblank : ¬ Blank D z := fun h => h.1 rx
      rw [if_neg nooff,if_neg noblank,← Finset.card_erase_of_mem hp]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp [ha,row_ne hD hp pz ha,col_missing cy ha]
      · simp [ha]
    · obtain ⟨q,hq,qz⟩ := mem_cols.1 cy
      have nooff : ¬ Off D z := fun h => rx h.1
      have noblank : ¬ Blank D z := fun h => h.2 cy
      rw [if_neg nooff,if_neg noblank,← Finset.card_erase_of_mem hq]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp [ha,col_ne hD hq qz ha,row_missing rx ha]
      · simp [ha]
    · have nooff : ¬ Off D z := fun h => rx h.1
      have hblank : Blank D z := ⟨rx,cy⟩
      rw [if_neg nooff,if_pos hblank]
      congr 1
      ext a
      simp only [Finset.mem_filter]
      by_cases ha : a ∈ D
      · simp [ha,row_missing rx ha,col_missing cy ha]
      · simp [ha]


theorem off_rows (hD : Rook D) (hr : 2 ≤ D.card) (x : Fin n) :
    (∃ y, Off D (x,y)) ↔ x ∈ rows D := by
  refine ⟨fun ⟨_,h⟩ => h.1,?_⟩
  intro hx
  obtain ⟨p,hp,pz⟩ := mem_rows.1 hx
  have pos : 0 < ((cols D).erase p.2).card := by
    rw [Finset.card_erase_of_mem (col_of_mem hp),cols_card hD]
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
  obtain ⟨hne,hcy⟩ := Finset.mem_erase.mp hy
  refine ⟨y,hx,hcy,?_⟩
  intro hm
  exact hne (congrArg Prod.snd (hD (x,y) hm p hp (Or.inl pz.symm)))

theorem off_cols (hD : Rook D) (hr : 2 ≤ D.card) (y : Fin n) :
    (∃ x, Off D (x,y)) ↔ y ∈ cols D := by
  refine ⟨fun ⟨_,h⟩ => h.2.1,?_⟩
  intro hy
  obtain ⟨p,hp,pz⟩ := mem_cols.1 hy
  have pos : 0 < ((rows D).erase p.1).card := by
    rw [Finset.card_erase_of_mem (row_of_mem hp),rows_card hD]
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨hne,hrx⟩ := Finset.mem_erase.mp hx
  refine ⟨x,hrx,hy,?_⟩
  intro hm
  exact hne (congrArg Prod.fst (hD (x,y) hm p hp (Or.inr pz.symm)))

theorem mem_iff (z : Fin n × Fin n) :
    z ∈ D ↔ z.1 ∈ rows D ∧ z.2 ∈ cols D ∧ ¬ Off D z := by
  classical
  refine ⟨fun hm => ⟨row_of_mem hm,col_of_mem hm,fun h => h.2.2 hm⟩,?_⟩
  rintro ⟨hr,hc,hn⟩
  by_contra hm
  exact hn ⟨hr,hc,hm⟩

theorem eq_of_off (hD : Rook D) (hE : Rook E) (hrD : 2 ≤ D.card) (hrE : 2 ≤ E.card)
    (h : ∀ z, Off D z ↔ Off E z) : D = E := by
  have rows_eq : rows D = rows E := by
    ext x
    rw [← off_rows hD hrD,← off_rows hE hrE]
    exact exists_congr (fun y => h (x,y))
  have cols_eq : cols D = cols E := by
    ext y
    rw [← off_cols hD hrD,← off_cols hE hrE]
    exact exists_congr (fun x => h (x,y))
  ext z
  rw [mem_iff (D:=D),mem_iff (D:=E),rows_eq,cols_eq,h z]

theorem row_exists (hD : Rook D) (hr : D.card < n) : ∃ x, x ∉ rows D := by
  classical
  by_contra! h
  have eq : rows D = Finset.univ := by
    ext x
    simp [h x]
  have he := congrArg Finset.card eq
  simp [rows_card hD] at he
  omega

theorem col_exists (hD : Rook D) (hr : D.card < n) : ∃ y, y ∉ cols D := by
  classical
  by_contra! h
  have eq : cols D = Finset.univ := by
    ext y
    simp [h y]
  have he := congrArg Finset.card eq
  simp [cols_card hD] at he
  omega

theorem blank_rows (hD : Rook D) (hr : D.card < n) (x : Fin n) :
    (∃ y, Blank D (x,y)) ↔ x ∉ rows D := by
  refine ⟨fun ⟨_,h⟩ => h.1,?_⟩
  intro hx
  obtain ⟨y,hy⟩ := col_exists hD hr
  exact ⟨y,hx,hy⟩

theorem blank_cols (hD : Rook D) (hr : D.card < n) (y : Fin n) :
    (∃ x, Blank D (x,y)) ↔ y ∉ cols D := by
  refine ⟨fun ⟨_,h⟩ => h.2,?_⟩
  intro hy
  obtain ⟨x,hx⟩ := row_exists hD hr
  exact ⟨x,hx,hy⟩

theorem projections_of_blank (hD : Rook D) (hE : Rook E) (hrD : D.card < n)
    (hrE : E.card < n) (he : ∀ z, Blank D z ↔ Blank E z) :
    rows D = rows E ∧ cols D = cols E := by
  classical
  constructor
  · ext x
    apply not_iff_not.mp
    rw [← blank_rows hD hrD, ← blank_rows hE hrE]
    exact exists_congr (fun y => he (x,y))
  · ext y
    apply not_iff_not.mp
    rw [← blank_cols hD hrD, ← blank_cols hE hrE]
    exact exists_congr (fun x => he (x,y))

theorem eq_singletons (hD : D.card = 1) (hE : E.card = 1) (he : rows D = rows E ∧ cols D = cols E) :
    D = E := by
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hD
  obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp hE
  have e1 : p.1 = q.1 := by simpa [rows] using he.1
  have e2 : p.2 = q.2 := by simpa [cols] using he.2
  rw [(Prod.ext e1 e2 : p = q)]

theorem full_projections (hD : Rook D) (h : D.card = n) :
    rows D = Finset.univ ∧ cols D = Finset.univ := by
  constructor
  · apply Finset.eq_univ_of_card
    rw [rows_card hD,h,Fintype.card_fin]
  · apply Finset.eq_univ_of_card
    rw [cols_card hD,h,Fintype.card_fin]

theorem eq_small (hn : n < 2) (h : D.card = E.card) : D = E := by
  by_cases hd : D.card = 0
  · rw [Finset.card_eq_zero.mp hd,Finset.card_eq_zero.mp (h.symm.trans hd)]
  have hex : D.Nonempty := Finset.card_pos.mp (by omega)
  have hey : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hex
  obtain ⟨b,hb⟩ := hey
  have all (p q : Fin n × Fin n) : p = q := by
    have hx := p.1.isLt
    have hy := p.2.isLt
    have hz := q.1.isLt
    have hw := q.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  ext p
  exact ⟨fun _ => (all b p) ▸ hb,fun _ => (all a p) ▸ ha⟩

end PEqualNP.Outside.L_meta_61161.Grid

namespace PEqualNP.Outside.L_meta_61161.Normalize

private theorem extendLabels {k s : Nat} (hk : k ≤ s) (u : Fin k → Fin s)
    (inj : Function.Injective u) :
    ∃ e : Equiv.Perm (Fin s), ∀ j, e (Fin.castLE hk j) = u j := by
  classical
  let f (i : Fin s) := if h : i.val < k then u ⟨i.val, h⟩ else i
  have maps : Set.MapsTo f {i : Fin s | i.val < k} (Finset.univ : Finset (Fin s)) :=
    fun _ _ => Finset.mem_univ _
  have injOn : Set.InjOn f {i : Fin s | i.val < k} := by
    intro i hi j hj eq
    change i.val < k at hi
    change j.val < k at hj
    have eq' : u ⟨i.val, hi⟩ = u ⟨j.val, hj⟩ := by simpa [f, hi, hj] using eq
    exact Fin.ext (congrArg (fun x : Fin k => x.val) (inj eq'))
  obtain ⟨g, hg⟩ := maps.exists_equiv_extend_of_card_eq (by rw [Finset.card_univ]) injOn
  let univEquiv : (Finset.univ : Finset (Fin s)) ≃ Fin s :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨g.trans univEquiv, fun j => ?_⟩
  change (g (Fin.castLE hk j)).val = u j
  rw [hg (Fin.castLE hk j) (show (Fin.castLE hk j).val < k from j.isLt)]
  simp [f, j.isLt]

private noncomputable def skip {s : Nat} (p : Fin (s + 1)) :
    Fin s ≃ {i : Fin (s + 1) // i ≠ p} :=
  Equiv.ofBijective (fun i => ⟨p.succAbove i, p.succAbove_ne i⟩) (by
    constructor
    · intro i j eq
      exact Fin.succAbove_right_injective (congrArg Subtype.val eq)
    · intro i
      obtain ⟨j, eq⟩ := Fin.exists_succAbove_eq i.property
      exact ⟨j, Subtype.ext eq⟩)

private def extendAt {α : Type*} [DecidableEq α] (p q : α)
    (e : {x : α // x ≠ p} ≃ {x : α // x ≠ q}) : Equiv.Perm α where
  toFun x := if h : x ≠ p then (e ⟨x, h⟩).val else q
  invFun y := if h : y ≠ q then (e.symm ⟨y, h⟩).val else p
  left_inv x := by
    by_cases h : x ≠ p
    · simp only [dite_eq_left h, dite_eq_left (e ⟨x, h⟩).property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h⟩)
    · simp only [dite_eq_right h, dite_eq_right (not_not_intro (rfl : q = q))]
      exact (not_not.mp h).symm
  right_inv y := by
    by_cases h : y ≠ q
    · simp only [dite_eq_left h, dite_eq_left (e.symm ⟨y, h⟩).property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, h⟩)
    · simp only [dite_eq_right h, dite_eq_right (not_not_intro (rfl : p = p))]
      exact (not_not.mp h).symm

private def restrictAt {α : Type*} {p q : α} (π : Equiv.Perm α) (hπ : π p = q) :
    {x : α // x ≠ p} ≃ {x : α // x ≠ q} where
  toFun x := ⟨π x, fun eq => x.property (π.injective (eq.trans hπ.symm))⟩
  invFun y := ⟨π.symm y, fun eq => y.property (by
    calc
      y.val = π (π.symm y) := (π.apply_symm_apply _).symm
      _ = π p := congrArg π eq
      _ = q := hπ)⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.val)
  right_inv y := Subtype.ext (π.apply_symm_apply y.val)

private noncomputable def forcedEquiv {s : Nat} {p q : Fin (s + 1)}
    (R : Fin s ≃ {i : Fin (s + 1) // i ≠ p})
    (C : Fin s ≃ {i : Fin (s + 1) // i ≠ q}) :
    Equiv.Perm (Fin s) ≃ {π : Equiv.Perm (Fin (s + 1)) // π p = q} :=
  Equiv.ofBijective
    (fun σ => ⟨extendAt p q (R.symm.trans (σ.trans C)), by simp [extendAt]⟩) (by
      constructor
      · intro σ τ eq
        apply Equiv.ext
        intro i
        have h := congrArg (fun π : {π : Equiv.Perm (Fin (s + 1)) // π p = q} =>
          π.val (R i).val) eq
        apply C.injective
        apply Subtype.ext
        simpa [extendAt, (R i).property] using h
      · intro π
        let E := restrictAt π.val π.property
        refine ⟨R.trans (E.trans C.symm), Subtype.ext ?_⟩
        apply Equiv.ext
        intro i
        by_cases hi : i ≠ p
        · simp [extendAt, hi, E, restrictAt]
        · have eq : i = p := not_not.mp hi
          subst i
          simp [extendAt, π.property])

private theorem forcedEquiv_apply {s : Nat} {p q : Fin (s + 1)}
    (R : Fin s ≃ {i : Fin (s + 1) // i ≠ p})
    (C : Fin s ≃ {i : Fin (s + 1) // i ≠ q}) (σ : Equiv.Perm (Fin s)) (i : Fin s) :
    (forcedEquiv R C σ).val (R i).val = (C (σ i)).val := by
  change extendAt p q (R.symm.trans (σ.trans C)) (R i).val = _
  simp [extendAt, (R i).property]

theorem raw_eq_avoid {n : Nat} (_hn : 2 ≤ n) {D : Finset (Fin n × Fin n)}
    (hD : Base.Rook D) (z : Fin n × Fin n) :
    Base.raw D z = Base.avoid (n-1) ((D.filter fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2).card) := by
  classical
  cases n with
  | zero => omega
  | succ s =>
    let T := D.filter fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2
    have memT (a : Fin (s + 1) × Fin (s + 1)) :
        a ∈ T ↔ a ∈ D ∧ a.1 ≠ z.1 ∧ a.2 ≠ z.2 := Finset.mem_filter
    let row (a : T) := (skip z.1).symm ⟨a.val.1, ((memT a.val).mp a.property).2.1⟩
    let col (a : T) := (skip z.2).symm ⟨a.val.2, ((memT a.val).mp a.property).2.2⟩
    have row_inj : Function.Injective row := by
      intro a b eq
      apply Subtype.ext
      exact hD a.val ((memT a.val).mp a.property).1 b.val ((memT b.val).mp b.property).1
        (Or.inl (congrArg Subtype.val ((skip z.1).symm.injective eq)))
    have col_inj : Function.Injective col := by
      intro a b eq
      apply Subtype.ext
      exact hD a.val ((memT a.val).mp a.property).1 b.val ((memT b.val).mp b.property).1
        (Or.inr (congrArg Subtype.val ((skip z.2).symm.injective eq)))
    have hk : T.card ≤ s := by simpa using Fintype.card_le_of_injective row row_inj
    let label := T.equivFin
    obtain ⟨er, hr⟩ := extendLabels hk (fun j => row (label.symm j))
      (row_inj.comp label.symm.injective)
    obtain ⟨ec, hc⟩ := extendLabels hk (fun j => col (label.symm j))
      (col_inj.comp label.symm.injective)
    let R := er.trans (skip z.1)
    let C := ec.trans (skip z.2)
    have hR (j : Fin T.card) : (R (Fin.castLE hk j)).val = (label.symm j).val.1 := by
      change ((skip z.1) (er (Fin.castLE hk j))).val = _
      simp [hr j, row]
    have hC (j : Fin T.card) : (C (Fin.castLE hk j)).val = (label.symm j).val.2 := by
      change ((skip z.2) (ec (Fin.castLE hk j))).val = _
      simp [hc j, col]
    let F := forcedEquiv R C
    have test (σ : Equiv.Perm (Fin s)) (j : Fin T.card) :
        (F σ).val (label.symm j).val.1 ≠ (label.symm j).val.2 ↔
          σ (Fin.castLE hk j) ≠ Fin.castLE hk j := by
      rw [← hR j, ← hC j]
      change (forcedEquiv R C σ).val (R (Fin.castLE hk j)).val ≠ _ ↔ _
      rw [forcedEquiv_apply]
      exact not_congr ((Subtype.coe_injective.comp C.injective).eq_iff)
    let P (σ : Equiv.Perm (Fin s)) := ∀ i : Fin s, i.val < T.card → σ i ≠ i
    let Q (π : {π : Equiv.Perm (Fin (s + 1)) // π z.1 = z.2}) :=
      ∀ a ∈ D, a.1 ≠ z.1 → π.val a.1 ≠ a.2
    have pred (σ : Equiv.Perm (Fin s)) : P σ ↔ Q (F σ) := by
      constructor
      · intro h a ha hrow
        by_cases hcol : a.2 = z.2
        · intro eq
          exact hrow ((F σ).val.injective (eq.trans (hcol.trans (F σ).property.symm)))
        · let a' : T := ⟨a, (memT a).mpr ⟨ha, hrow, hcol⟩⟩
          have hj := (label a').isLt
          simpa [a'] using (test σ (label a')).mpr (h _ hj)
      · intro h i hi
        let j : Fin T.card := ⟨i.val, hi⟩
        let a := label.symm j
        have ha := (memT a.val).mp a.property
        have eq : Fin.castLE hk j = i := Fin.ext rfl
        simpa only [eq] using (test σ j).mp (h a.val ha.1 ha.2.1)
    let flatten : {π : {π : Equiv.Perm (Fin (s + 1)) // π z.1 = z.2} // Q π} ≃
        {π : Equiv.Perm (Fin (s + 1)) // π z.1 = z.2 ∧
          ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2} :=
      { toFun := fun π => ⟨π.val.val, π.val.property, π.property⟩
        invFun := fun π => ⟨⟨π.val, π.property.1⟩, π.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change Base.raw D z = Base.avoid s T.card
    unfold Base.raw Base.avoid
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact (Fintype.card_congr ((F.subtypeEquiv pred).trans flatten)).symm

end PEqualNP.Outside.L_meta_61161.Normalize

namespace PEqualNP.Outside.L_meta_61161.Recurrence

private abbrev Perm (s : Nat) := Equiv.Perm (Fin s)

private def Avoids {s : Nat} (k : Nat) (π : Perm s) : Prop :=
  ∀ i : Fin s, i.val < k → π i ≠ i

private noncomputable def allowed (s k : Nat) : Finset (Perm s) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Avoids k)

private theorem mem_allowed {s k : Nat} {π : Perm s} :
    π ∈ allowed s k ↔ Avoids k π := by
  unfold allowed
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def pivot (s k : Nat) (hk : k ≤ s) : Fin (s+1) := ⟨k, Nat.lt_succ_of_le hk⟩

private def relabel (s k : Nat) (hk : k ≤ s) : Equiv.Perm (Fin (s+1)) :=
  Equiv.swap 0 (pivot s k hk)

private theorem relabel_zero (s k : Nat) (hk : k ≤ s) :
    relabel s k hk 0 = pivot s k hk := Equiv.swap_apply_left _ _

private theorem relabel_lt {s k : Nat} (hk : k ≤ s) (j : Fin s) :
    (relabel s k hk j.succ).val < k ↔ j.val < k := by
  by_cases he : j.succ = pivot s k hk
  · have hv : j.val+1 = k := congrArg Fin.val he
    simp only [he, relabel, Equiv.swap_apply_right, Fin.val_zero]
    omega
  · have hval : j.val+1 ≠ k := fun h => he (Fin.ext h)
    rw [relabel, Equiv.swap_apply_of_ne_of_ne j.succ_ne_zero he, Fin.val_succ]
    omega

private def relabelPerm {s k : Nat} (hk : k ≤ s) :
    (Fin (s+1) × Perm s) ≃ Perm (s+1) :=
  Equiv.Perm.decomposeFin.symm.trans (relabel s k hk).permCongr

private def lift {s k : Nat} (hk : k ≤ s) (ρ : Perm s) : Perm (s+1) :=
  relabelPerm hk (0,ρ)

private theorem eval_pivot {s k : Nat} (hk : k ≤ s) (b : Fin (s+1)) (ρ : Perm s) :
    relabelPerm hk (b,ρ) (pivot s k hk) = relabel s k hk b := by
  rw [relabelPerm, Equiv.trans_apply, Equiv.permCongr_apply, ← relabel_zero s k hk,
    Equiv.symm_apply_apply, Equiv.Perm.decomposeFin_symm_apply_zero]

private theorem lift_fixes_pivot {s k : Nat} (hk : k ≤ s) (ρ : Perm s) :
    lift hk ρ (pivot s k hk) = pivot s k hk := by
  rw [lift, eval_pivot, relabel_zero]

private theorem lift_apply {s k : Nat} (hk : k ≤ s) (ρ : Perm s) (j : Fin s) :
    lift hk ρ (relabel s k hk j.succ) = relabel s k hk (ρ j).succ := by
  simp [lift, relabelPerm]

private theorem lift_avoids {s k : Nat} (hk : k ≤ s) (ρ : Perm s) :
    Avoids k (lift hk ρ) ↔ Avoids k ρ := by
  constructor
  · intro h j hj hfixed
    have no := h (relabel s k hk j.succ) ((relabel_lt hk j).mpr hj)
    exact no (by rw [lift_apply, hfixed])
  · intro h i hi hfixed
    have hn : (relabel s k hk).symm i ≠ 0 := by
      intro he
      have eq : i = pivot s k hk := by
        rw [← relabel_zero s k hk, ← he, Equiv.apply_symm_apply]
      have iv : i.val = k := congrArg Fin.val eq
      omega
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hn
    have eq : relabel s k hk j.succ = i := by
      rw [hj, Equiv.apply_symm_apply]
    rw [← eq] at hi hfixed
    rw [lift_apply] at hfixed
    have same := (relabel s k hk).injective hfixed
    exact h j ((relabel_lt hk j).mp hi) (Fin.succ_injective _ same)

private theorem lift_surj_fixed {s k : Nat} (hk : k ≤ s) {π : Perm (s+1)}
    (h : π (pivot s k hk) = pivot s k hk) : ∃ ρ : Perm s, lift hk ρ = π := by
  obtain ⟨⟨b,ρ⟩,rfl⟩ := (relabelPerm hk).surjective π
  rw [eval_pivot, ← relabel_zero s k hk] at h
  have zero : b = 0 := (relabel s k hk).injective h
  subst b
  exact ⟨ρ,rfl⟩

private theorem one_more {s k : Nat} (hk : k ≤ s) (π : Perm (s+1)) :
    Avoids (k+1) π ↔ Avoids k π ∧ π (pivot s k hk) ≠ pivot s k hk := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h (pivot s k hk) (by simp [pivot])⟩
  · rintro ⟨h,fixed⟩ i hi
    by_cases before : i.val < k
    · exact h i before
    · have e : i = pivot s k hk := by
        apply Fin.ext
        change i.val = k
        omega
      simpa only [e] using fixed

theorem step (s k : Nat) (hk : k ≤ s) :
    Base.avoid (s+1) (k+1) + Base.avoid s k = Base.avoid (s+1) k := by
  classical
  let fixes (π : Perm (s+1)) : Prop := π (pivot s k hk) = pivot s k hk
  have addNew : ((allowed (s+1) k).filter fun π => ¬ fixes π) =
      allowed (s+1) (k+1) := by
    ext π
    simp only [Finset.mem_filter, mem_allowed, fixes]
    exact (one_more hk π).symm
  have fixedImage : (allowed s k).image (lift hk) = (allowed (s+1) k).filter fixes := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_image, mem_allowed]
    constructor
    · rintro ⟨ρ,hρ,rfl⟩
      exact ⟨(lift_avoids hk ρ).mpr hρ,lift_fixes_pivot hk ρ⟩
    · rintro ⟨hπ,hp⟩
      obtain ⟨ρ,rfl⟩ := lift_surj_fixed hk hp
      exact ⟨ρ,(lift_avoids hk ρ).mp hπ,rfl⟩
  have lift_inj : Function.Injective (lift hk) := fun a b h =>
    congrArg Prod.snd ((relabelPerm hk).injective h)
  have cards := Finset.card_filter_add_card_filter_not (s := allowed (s+1) k) fixes
  rw [addNew, ← fixedImage, Finset.card_image_of_injective _ lift_inj, Nat.add_comm] at cards
  exact cards

theorem small : Base.avoid 2 2 = 1 ∧ Base.avoid 2 0 = 2 := by
  have projected : ∀ k (inst : DecidablePred (Avoids (s := 2) k)),
      Base.avoid 2 k = (@Finset.filter _ (Avoids k) inst Finset.univ).card := by
    intro k inst
    change (allowed 2 k).card = _
    congr 1
    ext π
    simp only [mem_allowed, Finset.mem_filter, Finset.mem_univ, true_and]
  have allTwo : ((Finset.univ : Finset (Perm 2)).filter
      (fun π => ∀ i : Fin 2, i.val < 2 → π i ≠ i)).card = 1 := by
    decide +kernel
  have none : ((Finset.univ : Finset (Perm 2)).filter
      (fun π => ∀ i : Fin 2, i.val < 0 → π i ≠ i)).card = 2 := by
    decide +kernel
  exact ⟨(projected 2 _).trans allTwo,(projected 0 _).trans none⟩

theorem mod_eq_iff_dvd_add (M a b : Nat) : (a+b)%M = a%M ↔ M ∣ b := by
  constructor
  · intro h
    have h' : a+b ≡ a+0 [MOD M] := by
      simpa only [Nat.ModEq, Nat.add_zero] using h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a h')
  · intro h
    have h' := (Nat.modEq_zero_iff_dvd.mpr h).add_left a
    simpa only [Nat.ModEq, Nat.add_zero] using h'

end PEqualNP.Outside.L_meta_61161.Recurrence

namespace PEqualNP.Outside.L_meta_61161.Collapsed

open Base
open Classical

noncomputable section

variable {n : Nat} {D E : Finset (Fin n × Fin n)}

private theorem mem_rows_iff {x : Fin n} :
    x ∈ rows D ↔ ∃ y, (x,y) ∈ D := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩, hab, hax⟩ := Finset.mem_image.mp hx
    change a = x at hax
    subst a
    exact ⟨b, hab⟩
  · rintro ⟨y, hy⟩
    exact Finset.mem_image.mpr ⟨(x,y), hy, rfl⟩

private theorem mem_cols_iff {y : Fin n} :
    y ∈ cols D ↔ ∃ x, (x,y) ∈ D := by
  constructor
  · intro hy
    obtain ⟨⟨a,b⟩, hab, hby⟩ := Finset.mem_image.mp hy
    change b = y at hby
    subst b
    exact ⟨a, hab⟩
  · rintro ⟨x, hx⟩
    exact Finset.mem_image.mpr ⟨(x,y), hx, rfl⟩

private theorem card_cols (hD : Rook D) : (cols D).card = D.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact hD a ha b hb (Or.inr hab)

private theorem mask_row_of_mem (hD : Rook D) {x c j : Fin n} (hc : (x,c) ∈ D) :
    mask D (x,j) ↔ j ∈ cols D ∧ j ≠ c := by
  have hx : x ∈ rows D := mem_rows_iff.mpr ⟨c, hc⟩
  simp only [mask, Off, Blank, hx, true_and, not_true_eq_false, false_and, or_false]
  constructor
  · rintro ⟨hj, hn⟩
    exact ⟨hj, fun h => hn (by rwa [h])⟩
  · rintro ⟨hj, hne⟩
    refine ⟨hj, fun hd => ?_⟩
    exact hne (congrArg Prod.snd (hD _ hd _ hc (Or.inl rfl)))

private theorem mask_row_of_notMem {x j : Fin n} (hx : x ∉ rows D) :
    mask D (x,j) ↔ j ∉ cols D := by
  simp [mask, Off, Blank, hx]

private theorem row_large (hD : Rook D) (hr : 3 ≤ D.card) (x : Fin n) :
    x ∈ rows D ↔
    ∃ y j k, mask D (x,j) ∧ mask D (y,j) ∧ mask D (x,k) ∧ ¬mask D (y,k) := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := mem_rows_iff.mp hx
    have hc' : c ∈ cols D := mem_cols_iff.mpr ⟨x, hc⟩
    have hsize := card_cols hD
    have h₁ : 0 < ((cols D).erase c).card := by
      rw [Finset.card_erase_of_mem hc']
      omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp h₁
    have h₂ : 0 < (((cols D).erase c).erase d).card := by
      rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc']
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h₂
    obtain ⟨hjD, hjc⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).symm
    have hjd : j ≠ d := (Finset.mem_erase.mp hj).1
    obtain ⟨hdc, hdD⟩ := Finset.mem_erase.mp hd
    obtain ⟨y, hy⟩ := mem_cols_iff.mp hdD
    exact ⟨y, j, d, (mask_row_of_mem hD hc).mpr ⟨hjD, hjc⟩,
      (mask_row_of_mem hD hy).mpr ⟨hjD, hjd⟩, (mask_row_of_mem hD hc).mpr ⟨hdD, hdc⟩,
      fun h => ((mask_row_of_mem hD hy).mp h).2 rfl⟩
  · rintro ⟨y, j, k, hxj, hyj, hxk, hyk⟩
    by_contra hx
    have hj : j ∉ cols D := (mask_row_of_notMem hx).mp hxj
    have hy : y ∉ rows D := by
      intro hy
      obtain ⟨d, hd⟩ := mem_rows_iff.mp hy
      exact hj ((mask_row_of_mem hD hd).mp hyj).1
    exact hyk ((mask_row_of_notMem hy).mpr ((mask_row_of_notMem hx).mp hxk))

private theorem row_two (hD : Rook D) (hr : D.card = 2) (hn : n ≠ 3) (x : Fin n) :
    x ∈ rows D ↔ (Finset.univ.filter (fun y : Fin n => mask D (x,y))).card = 1 := by
  have hcard : (cols D).card = 2 := (card_cols hD).trans hr
  by_cases hx : x ∈ rows D
  · obtain ⟨c, hc⟩ := mem_rows_iff.mp hx
    have hc' : c ∈ cols D := mem_cols_iff.mpr ⟨x, hc⟩
    have he : (Finset.univ.filter (fun y : Fin n => mask D (x,y))) = (cols D).erase c := by
      ext y
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
        using (mask_row_of_mem hD (j := y) hc)
    simp [hx, he, Finset.card_erase_of_mem hc', hcard]
  · have he : (Finset.univ.filter (fun y : Fin n => mask D (x,y))) = (cols D)ᶜ := by
      ext y
      simp [mask_row_of_notMem hx]
    have hcnt : (Finset.univ.filter (fun y : Fin n => mask D (x,y))).card = n-2 := by
      rw [he, Finset.card_compl, Fintype.card_fin, hcard]
    have hne : n-2 ≠ 1 := by omega
    simp [hx, hcnt, hne]

private theorem sameRows (hD : Rook D) (hE : Rook E) (hs : D.card = E.card) (hr : 2 ≤ D.card)
    (hsmall : D.card ≠ 2 ∨ n ≠ 3) (hm : ∀ z, mask D z ↔ mask E z) : rows D = rows E := by
  ext x
  by_cases ht : D.card = 2
  · have hn := hsmall.resolve_left (not_ne_iff.mpr ht)
    rw [row_two hD ht hn x, row_two hE (hs.symm.trans ht) hn x]
    have hf : (Finset.univ.filter (fun y : Fin n => mask D (x,y))) =
        Finset.univ.filter (fun y : Fin n => mask E (x,y)) := by
      exact Finset.filter_congr fun y _ => hm (x,y)
    rw [hf]
  · have h3D : 3 ≤ D.card := by omega
    have h3E : 3 ≤ E.card := by omega
    simp only [row_large hD h3D, row_large hE h3E, hm]

private def transpose (D : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  D.image Prod.swap

private theorem mem_transpose {z : Fin n × Fin n} : z ∈ transpose D ↔ z.swap ∈ D := by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    simpa using hw
  · intro hz
    exact Finset.mem_image.mpr ⟨z.swap, hz, by simp⟩

private theorem rook_transpose (hD : Rook D) : Rook (transpose D) := by
  intro a ha b hb hab
  apply Prod.swap_injective
  apply hD _ (mem_transpose.mp ha) _ (mem_transpose.mp hb)
  rcases hab with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem card_transpose : (transpose D).card = D.card :=
  Finset.card_image_of_injective _ Prod.swap_injective

private theorem rows_transpose : rows (transpose D) = cols D := by
  simp [rows, cols, transpose, Finset.image_image, Function.comp_def]

private theorem cols_transpose : cols (transpose D) = rows D := by
  simp [rows, cols, transpose, Finset.image_image, Function.comp_def]

private theorem mask_transpose (z : Fin n × Fin n) : mask (transpose D) z ↔ mask D z.swap := by
  simp only [mask, Off, Blank, rows_transpose, cols_transpose, mem_transpose, Prod.fst_swap, Prod.snd_swap]
  tauto

theorem identify (hD : Rook D) (hE : Rook E) (hs : D.card = E.card) (hr : 2 ≤ D.card)
    (hsmall : D.card ≠ 2 ∨ n ≠ 3) (hm : ∀ z, mask D z ↔ mask E z) : D = E := by
  have hR : rows D = rows E := sameRows hD hE hs hr hsmall hm
  have hC : cols D = cols E := by
    have hmask : ∀ z, mask (transpose D) z ↔ mask (transpose E) z := by
      intro z
      simpa only [mask_transpose] using hm z.swap
    have hS := sameRows (rook_transpose hD) (rook_transpose hE)
      (by simpa only [card_transpose] using hs) (by simpa only [card_transpose] using hr)
      (by simpa only [card_transpose] using hsmall) hmask
    simpa only [rows_transpose] using hS
  ext z
  have hd : z ∈ D → z.1 ∈ rows E ∧ z.2 ∈ cols E := by
    intro hz
    rw [← hR, ← hC]
    exact ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have he : z ∈ E → z.1 ∈ rows E ∧ z.2 ∈ cols E := by
    intro hz
    exact ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have h := hm z
  simp only [mask, Off, Blank, hR, hC] at h
  tauto

end

end PEqualNP.Outside.L_meta_61161.Collapsed

namespace PEqualNP.Outside.L_meta_61161.Classification

open Base Grid

variable {n : Nat} {D E : Finset (Fin n × Fin n)}

noncomputable def profile (D : Finset (Fin n × Fin n)) (a b c : Nat) (z : Fin n × Fin n) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if Off D z then c else if Blank D z then a else b

noncomputable def twoProfile (D : Finset (Fin n × Fin n)) (a b : Nat) (z : Fin n × Fin n) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if Blank D z then a else b

theorem table (hn : 2 ≤ n) (hD : Rook D) {r M : Nat} (hd : D.card = r)
    (z : Fin n × Fin n) :
    cofactor M D z = profile D (avoid (n-1) r % M) (avoid (n-1) (r-1) % M)
      (avoid (n-1) (r-2) % M) z := by
  classical
  unfold cofactor
  rw [Normalize.raw_eq_avoid hn hD z]
  rw [← Finset.filter_congr_decidable D (fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2)
    (fun _ => Classical.propDecidable _), residual_card hD z, hd]
  by_cases h : Off D z <;> by_cases hb : Blank D z <;> simp [profile,h,hb]

private theorem no_blank_of_off {z : Fin n × Fin n} (h : Off D z) : ¬ Blank D z :=
  fun h' => h'.1 h.1

private theorem profile_two {a b c : Nat} (h : c = b ∨ D.card = 1)
    (z : Fin n × Fin n) : profile D a b c z = twoProfile D a b z := by
  classical
  by_cases ho : Off D z
  · rcases h with h | h
    · simp [profile,twoProfile,ho,no_blank_of_off ho,h]
    · have := off_card_ge z ho
      omega
  · simp [profile,twoProfile,ho]

private theorem profile_off {a b c : Nat} (h : c ≠ b) (ha : c ≠ a)
    (z : Fin n × Fin n) : profile D a b c z = c ↔ Off D z := by
  classical
  by_cases ho : Off D z <;> by_cases hb : Blank D z <;>
    simp [profile,ho,hb,h.symm,ha.symm]

private theorem profile_mask {a b c : Nat} (h : c ≠ b) (ha : a = c)
    (z : Fin n × Fin n) : profile D a b c z = c ↔ mask D z := by
  classical
  by_cases ho : Off D z <;> by_cases hb : Blank D z <;>
    simp [profile,mask,ho,hb,h.symm,ha]

private theorem twoProfile_iff_projection (hD : Rook D) (hE : Rook E) (hnd : D.card < n)
    (hne : E.card < n) {a b : Nat} (hab : a ≠ b) :
    (∀ z, twoProfile D a b z = twoProfile E a b z) ↔ rows D = rows E ∧ cols D = cols E := by
  classical
  have iff_blank {F : Finset (Fin n × Fin n)} (z : Fin n × Fin n) :
      twoProfile F a b z = a ↔ Blank F z := by
    by_cases hb : Blank F z <;> simp [twoProfile,hb,hab.symm]
  constructor
  · intro he
    apply projections_of_blank hD hE hnd hne
    intro z
    rw [← iff_blank (F:=D), ← iff_blank (F:=E), he z]
  · rintro ⟨hr,hc⟩ z
    have eq_blank : Blank D z ↔ Blank E z := by simp [Blank,hr,hc]
    by_cases h : Blank D z
    · simp [twoProfile,h,eq_blank.mp h]
    · simp [twoProfile,h,(not_congr eq_blank).mp h]

private theorem small_colors (M : Nat) (hm : 2 ≤ M) :
    avoid 2 2 % M ≠ avoid 2 0 % M := by
  rw [Recurrence.small.1,Recurrence.small.2]
  by_cases hc : M = 2
  · subst M
    decide
  · rw [Nat.mod_eq_of_lt (by omega : 1 < M),Nat.mod_eq_of_lt (by omega : 2 < M)]
    decide

def conclusion (r M : Nat) (D E : Finset (Fin n × Fin n)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if ¬ M ∣ avoid (n-2) (r-2) then D = E
  else if ¬ M ∣ avoid (n-2) (r-1) then rows D = rows E ∧ cols D = cols E
  else True

theorem classify (r M : Nat) (hM : 2 ≤ M)
    (hD : Rook D) (hE : Rook E) (hd : D.card = r) (he : E.card = r) :
    (∀ z, cofactor M D z = cofactor M E z) ↔ conclusion r M D E := by
  classical
  by_cases trivial_case : n < 2 ∨ r = 0
  · have same : D = E := by
      rcases trivial_case with h | h
      · exact eq_small h (hd.trans he.symm)
      · rw [Finset.card_eq_zero.mp (hd.trans h),Finset.card_eq_zero.mp (he.trans h)]
    subst E
    by_cases hdv : M ∣ avoid (n-2) (r-2) <;> by_cases hdv' : M ∣ avoid (n-2) (r-1) <;>
      simp [conclusion,hdv,hdv']
  have hn : 2 ≤ n := by omega
  have pos : 0 < r := by omega
  have rle : r ≤ n := hd ▸ card_le hD
  let a := avoid (n-1) r % M
  let b := avoid (n-1) (r-1) % M
  let c := avoid (n-1) (r-2) % M
  simp only [table hn hD hd,table hn hE he]
  change (∀ z, profile D a b c z = profile E a b c z) ↔ conclusion r M D E
  have beta (hlt : r < n) : a = b ↔ M ∣ avoid (n-2) (r-1) := by
    have step := Recurrence.step (n-2) (r-1) (by omega)
    rw [show n-2+1 = n-1 by omega,show r-1+1 = r by omega] at step
    change avoid (n-1) r % M = avoid (n-1) (r-1) % M ↔ _
    rw [← step]
    exact eq_comm.trans (Recurrence.mod_eq_iff_dvd_add _ _ _)
  have gamma (hr : 2 ≤ r) : c = b ↔ M ∣ avoid (n-2) (r-2) := by
    have step := Recurrence.step (n-2) (r-2) (by omega)
    rw [show n-2+1 = n-1 by omega,show r-2+1 = r-1 by omega] at step
    change avoid (n-1) (r-2) % M = avoid (n-1) (r-1) % M ↔ _
    rw [← step]
    exact Recurrence.mod_eq_iff_dvd_add _ _ _
  have reduce_two (hc : c = b ∨ r = 1) :
      (∀ z, profile D a b c z = profile E a b c z) ↔
        ∀ z, twoProfile D a b z = twoProfile E a b z := by
    have dk : c = b ∨ D.card = 1 := hc.imp id (hd.trans ·)
    have ek : c = b ∨ E.card = 1 := hc.imp id (he.trans ·)
    simp only [profile_two dk,profile_two ek]
  by_cases hg : M ∣ avoid (n-2) (r-2)
  · by_cases full : r = n
    · have hDfull := full_projections hD (hd.trans full)
      have hEfull := full_projections hE (he.trans full)
      have hproj : rows D = rows E ∧ cols D = cols E :=
        ⟨hDfull.1.trans hEfull.1.symm,hDfull.2.trans hEfull.2.symm⟩
      have comp := (reduce_two (Or.inl ((gamma (by omega)).2 hg))).2 (fun z => by
        simp [twoProfile,Blank,hDfull.1,hEfull.1])
      by_cases hb : M ∣ avoid (n-2) (r-1) <;> simp [conclusion,hg,hb,comp,hproj]
    · have hlt : r < n := by omega
      have pass : c = b ∨ r = 1 := by
        by_cases hr : 2 ≤ r
        · exact Or.inl ((gamma hr).2 hg)
        · exact Or.inr (by omega)
      rw [reduce_two pass]
      by_cases hb : M ∣ avoid (n-2) (r-1)
      · have hab := (beta hlt).2 hb
        simp [conclusion,hg,hb,twoProfile,hab]
      · have hab : a ≠ b := fun h => hb ((beta hlt).1 h)
        simpa [conclusion,hg,hb] using
          (twoProfile_iff_projection hD hE (hd.trans_lt hlt) (he.trans_lt hlt) hab)
  · have finish : (∀ z, profile D a b c z = profile E a b c z) ↔ D = E := by
      by_cases one : r = 1
      · have hr : r < n := by omega
        have hb : ¬ M ∣ avoid (n-2) (r-1) := by simpa [one] using hg
        have hab : a ≠ b := fun h => hb ((beta hr).1 h)
        rw [reduce_two (Or.inr one),
          twoProfile_iff_projection hD hE (hd.trans_lt hr) (he.trans_lt hr) hab]
        exact ⟨eq_singletons (hd.trans one) (he.trans one),fun h => by simp [h]⟩
      · have hr : 2 ≤ r := by omega
        have hcb : c ≠ b := fun h => hg ((gamma hr).1 h)
        constructor
        · intro equality
          by_cases hac : a = c
          · have small_case : D.card ≠ 2 ∨ n ≠ 3 := by
              by_cases hs : n = 3
              · left
                intro ht
                have htwo : r = 2 := hd.symm.trans ht
                exact small_colors M hM (by simpa [a,c,hs,htwo] using hac)
              · exact Or.inr hs
            apply Collapsed.identify hD hE (hd.trans he.symm) (by omega) small_case
            intro z
            rw [← profile_mask (D:=D) hcb hac, ← profile_mask (D:=E) hcb hac, equality z]
          · apply eq_of_off hD hE (by omega) (by omega)
            intro z
            rw [← profile_off (D:=D) hcb (fun heq => hac heq.symm), ← profile_off (D:=E) hcb (fun heq => hac heq.symm), equality z]
        · rintro rfl z
          rfl
    simpa [conclusion,hg] using finish

end PEqualNP.Outside.L_meta_61161.Classification

theorem PEqualNP.Outside.L_meta_61161 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n r M : Nat), 2 ≤ M →
    let I := Fin n
    let B := Finset (I × I)
    let rook := fun (D : B) => ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b
    let avoid := fun (s k : Nat) => (Finset.univ.filter (fun π : Equiv.Perm (Fin s) =>
      ∀ i : Fin s, i.val < k → π i ≠ i)).card
    let cofactor := fun (D : B) (z : I × I) => (Finset.univ.filter
      (fun π : Equiv.Perm I => π z.1 = z.2 ∧
        ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card % M
    ∀ D E : B, rook D → rook E → D.card = r → E.card = r →
      ((∀ z, cofactor D z = cofactor E z) ↔
        if ¬ M ∣ avoid (n-2) (r-2) then D = E
        else if ¬ M ∣ avoid (n-2) (r-1) then
          D.image Prod.fst = E.image Prod.fst ∧ D.image Prod.snd = E.image Prod.snd
        else True) := by
  intro n r M hM
  dsimp only
  intro D E hD hE hd he
  have proof := PEqualNP.Outside.L_meta_61161.Classification.classify r M hM hD hE hd he
  simp only [PEqualNP.Outside.L_meta_61161.Base.cofactor, PEqualNP.Outside.L_meta_61161.Base.raw,
    PEqualNP.Outside.L_meta_61161.Base.avoid, PEqualNP.Outside.L_meta_61161.Classification.conclusion,
    PEqualNP.Outside.L_meta_61161.Base.rows, PEqualNP.Outside.L_meta_61161.Base.cols] at proof
  convert proof using 1 <;> congr
  apply iff_of_eq
  have same_ite (p q : Prop) (d : Decidable p) (e : Decidable q)
      (x x' y y' : Prop) (hp : p = q) (hx : x = x') (hy : y = y') :
      @ite Prop p d x y = @ite Prop q e x' y' := by
    subst q
    rw [hx, hy, Subsingleton.elim d e]
  refine same_ite _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · congr
  · rfl
  · refine same_ite _ _ _ _ _ _ _ _ ?_ ?_ ?_
    · congr
    · congr <;> (funext x y; exact Subsingleton.elim _ _)
    · rfl
