import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1585

open scoped BigOperators Classical

private def localEdge (C : Finset (Fin 8)) (a b : Fin 8) : Prop := a ∈ C ∨ b ∈ C

private instance (C : Finset (Fin 8)) (a b : Fin 8) : Decidable (localEdge C a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def localPhysical (C : Finset (Fin 8)) : Prop :=
  localEdge C 0 1 ∧ localEdge C 2 3 ∧ localEdge C 4 5 ∧ localEdge C 6 7 ∧
  localEdge C 0 4 ∧ localEdge C 2 4 ∧ localEdge C 5 6

private instance (C : Finset (Fin 8)) : Decidable (localPhysical C) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem localMin (C : Finset (Fin 8)) : localPhysical C → 4 ≤ C.card := by
  have aux : ∀ C : Finset (Fin 8), localPhysical C → 4 ≤ C.card := by decide
  exact aux C

private def localOptions (a b : Bool) : Finset (Finset (Fin 8)) :=
  Finset.univ.filter fun C => localPhysical C ∧ C.card = 4 ∧
    (a = true ↔ (0 : Fin 8) ∈ C) ∧ (b = true ↔ (2 : Fin 8) ∈ C)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem cardLocalOptions (a b : Bool) :
    (localOptions a b).card = if a && b then 3 else 1 := by
  cases a <;> cases b <;> decide

private def slice {k : Nat} (C : Finset (Fin k × Fin 8)) (i : Fin k) : Finset (Fin 8) :=
  Finset.univ.filter fun a => (i,a) ∈ C

private theorem memSlice {k : Nat} (C : Finset (Fin k × Fin 8)) (i : Fin k) (a : Fin 8) :
    a ∈ slice C i ↔ (i,a) ∈ C := by simp [slice]

private def row {k : Nat} (i : Fin k) (s : Finset (Fin 8)) : Finset (Fin k × Fin 8) :=
  s.map ⟨fun a => (i,a), fun _ _ h => congrArg Prod.snd h⟩

private theorem memRow {k : Nat} (i j : Fin k) (a : Fin 8) (s : Finset (Fin 8)) :
    (j,a) ∈ row i s ↔ i = j ∧ a ∈ s := by
  rw [row, Finset.mem_map]
  change (∃ b ∈ s, (i,b) = (j,a)) ↔ _
  constructor
  · rintro ⟨b, hb, eq⟩
    have e : b = a := congrArg Prod.snd eq
    exact ⟨congrArg Prod.fst eq, e ▸ hb⟩
  · rintro ⟨rfl, ha⟩
    exact ⟨a, ha, rfl⟩

private def join {k : Nat} (s : Fin k → Finset (Fin 8)) : Finset (Fin k × Fin 8) :=
  Finset.univ.biUnion fun i => row i (s i)

private theorem memJoin {k : Nat} (s : Fin k → Finset (Fin 8)) (i : Fin k) (a : Fin 8) :
    (i,a) ∈ join s ↔ a ∈ s i := by simp [join, memRow]

private theorem cardJoin {k : Nat} (s : Fin k → Finset (Fin 8)) :
    (join s).card = ∑ i, (s i).card := by
  unfold join
  rw [Finset.card_biUnion]
  · simp [row]
  intro i _ j _ hij
  change Disjoint (row i (s i)) (row j (s j))
  rw [Finset.disjoint_left]
  rintro ⟨a,b⟩ hi hj
  exact hij ((memRow _ _ _ _ |>.mp hi).1.trans (memRow _ _ _ _ |>.mp hj).1.symm)

private theorem cardSlices {k : Nat} (C : Finset (Fin k × Fin 8)) :
    C.card = ∑ i, (slice C i).card := by
  rw [← cardJoin]
  congr 1
  ext ⟨i,a⟩
  rw [memJoin, memSlice]

private theorem physicalPart (k : Nat) (X Y : Finset (Fin k)) :
    let edge := fun (C : Finset (Fin k × Fin 8)) (i : Fin k) (x y : Fin 8) =>
      (i,x) ∈ C ∨ (i,y) ∈ C
    let physical := fun (C : Finset (Fin k × Fin 8)) =>
      (∀ i, edge C i 0 1 ∧ edge C i 2 3 ∧ edge C i 4 5 ∧ edge C i 6 7 ∧
        edge C i 0 4 ∧ edge C i 2 4 ∧ edge C i 5 6) ∧
      (∀ i, i ∈ X ↔ (i,0) ∈ C) ∧ (∀ i, i ∈ Y ↔ (i,2) ∈ C)
    ∀ [DecidablePred (fun C => physical C ∧ C.card = 4*k)],
      (∀ C, physical C → 4*k ≤ C.card) ∧
      (Finset.univ.filter (fun C => physical C ∧ C.card = 4*k)).card = 3 ^ (X ∩ Y).card := by
  classical
  intro edge physical dec
  let opt (i : Fin k) := localOptions (decide (i ∈ X)) (decide (i ∈ Y))
  have coverCondition (C : Finset (Fin k × Fin 8)) :
      physical C ↔ (∀ i, localPhysical (slice C i)) ∧
        (∀ i, i ∈ X ↔ (0 : Fin 8) ∈ slice C i) ∧
        (∀ i, i ∈ Y ↔ (2 : Fin 8) ∈ slice C i) := by
    simp [physical, edge, localPhysical, localEdge, memSlice]
  have fourSum : (∑ _i : Fin k, 4) = 4 * k := by simp [Nat.mul_comm]
  constructor
  · intro C hC
    rw [cardSlices, ← fourSum]
    exact Finset.sum_le_sum fun i _ => localMin _ (((coverCondition C).mp hC).1 i)
  let results : Finset (Finset (Fin k × Fin 8)) := Finset.univ.filter
    fun C => physical C ∧ C.card = 4*k
  have memResults (C : Finset (Fin k × Fin 8)) : C ∈ results ↔ ∀ i, slice C i ∈ opt i := by
    simp only [results, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [coverCondition]
    constructor
    · rintro ⟨⟨cov, px, py⟩, hc⟩ i
      have hi : (slice C i).card = 4 := by
        have lower (j : Fin k) : 4 ≤ (slice C j).card := localMin _ (cov j)
        apply le_antisymm _ (lower i)
        by_contra! h
        have ltSum : (∑ _j : Fin k, 4) < ∑ j : Fin k, (slice C j).card :=
          Finset.sum_lt_sum (fun j _ => lower j) ⟨i, Finset.mem_univ i, h⟩
        rw [fourSum, ← cardSlices, hc] at ltSum
        exact (Nat.lt_irrefl _) ltSum
      simp [opt, localOptions, cov i, px i, py i, hi]
    · intro hs
      have facts (i : Fin k) := by
        simpa [opt, localOptions] using hs i
      refine ⟨⟨fun i => (facts i).1, fun i => (facts i).2.2.1,
        fun i => (facts i).2.2.2⟩, ?_⟩
      rw [cardSlices, ← fourSum]
      exact Finset.sum_congr rfl fun i _ => (facts i).2.1
  change results.card = _
  let eqv : results ≃ ((i : Fin k) → opt i) :=
    { toFun := fun C i => ⟨slice C i, (memResults C).mp C.property i⟩
      invFun := fun s => ⟨join (fun i => s i), (memResults _).mpr fun i => by
        have eq : slice (join fun j => (s j).val) i = (s i).val := by
          ext a; rw [memSlice, memJoin]
        rw [eq]; exact (s i).property⟩
      left_inv := fun C => by
        apply Subtype.ext
        ext ⟨i,a⟩
        rw [memJoin, memSlice]
      right_inv := fun s => by
        funext i
        apply Subtype.ext
        ext a
        rw [memSlice, memJoin] }
  rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_pi]
  simp only [Fintype.card_coe, opt, cardLocalOptions, Bool.and_eq_true, decide_eq_true_eq,
    ← Finset.mem_inter]
  rw [← Finset.prod_filter]
  rw [Finset.prod_const]
  have heq : (Finset.univ.filter fun i => i ∈ X ∩ Y) = X ∩ Y := by
    ext i
    simp
  rw [heq]

private def cover {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def pattern {k n : Nat} (p : Fin k → Fin n) (C : Finset (Fin n))
    (X : Finset (Fin k)) : Prop := ∀ i, i ∈ X ↔ p i ∈ C

private def optimal {n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (K : Nat) (I O C : Finset (Fin n)) : Prop :=
  cover G C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O

private def splice {n : Nat} (L C E : Finset (Fin n)) : Finset (Fin n) :=
  (C ∩ L) ∪ (E \ L)

private theorem memSplice {n : Nat} (L C E : Finset (Fin n)) (v : Fin n) :
    v ∈ splice L C E ↔ (v ∈ L ∧ v ∈ C) ∨ (v ∉ L ∧ v ∈ E) := by
  simp only [splice, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

private theorem spliceSum {n : Nat} (L C E : Finset (Fin n)) (w : Fin n → Nat) :
    (splice L C E).sum w + (splice L E C).sum w = C.sum w + E.sum w := by
  have d (B F : Finset (Fin n)) : Disjoint (B ∩ L) (F \ L) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv').2 (Finset.mem_inter.mp hv).2
  have part (B : Finset (Fin n)) : (B ∩ L).sum w + (B \ L).sum w = B.sum w := by
    rw [← Finset.sum_union (d B B)]
    congr 1
    ext v
    rw [show (B ∩ L) ∪ (B \ L) = splice L B B from rfl, memSplice]
    tauto
  rw [splice, splice, Finset.sum_union (d C E), Finset.sum_union (d E C),
    ← part C, ← part E]
  ac_rfl

private theorem spliceOptimal {n : Nat} {G : Finset (Fin n × Fin n)} {w : Fin n → Nat}
    {K : Nat} {A D I O C E : Finset (Fin n)}
    (sep : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (minW : ∀ C, cover G C → K ≤ C.sum w)
    (hC : optimal G w K I O C) (hE : optimal G w K I O E)
    (cut : C ∩ D = E ∩ D) : optimal G w K I O (splice (A \ D) C E) := by
  have hc' (v : Fin n) (hv : v ∈ D) : v ∈ C ↔ v ∈ E := by
    have hh := Finset.ext_iff.mp cut v
    simpa [hv] using hh
  have sc (B F : Finset (Fin n)) (b : cover G B) (f : cover G F)
      (same : ∀ v ∈ D, v ∈ B ↔ v ∈ F) : cover G (splice (A \ D) B F) := by
    intro e he
    have b' := b e he
    have f' := f e he
    simp only [memSplice, Finset.mem_sdiff]
    by_cases hd₁ : e.1 ∈ D
    · have same₁ := same e.1 hd₁
      by_cases hd₂ : e.2 ∈ D
      · tauto
      · tauto
    · by_cases hd₂ : e.2 ∈ D
      · have same₂ := same e.2 hd₂
        tauto
      · have sep' := sep e he hd₁ hd₂
        tauto
  have cCE := sc C E hC.1 hE.1 hc'
  have cEC := sc E C hE.1 hC.1 (fun v hv => (hc' v hv).symm)
  have ws := spliceSum (A \ D) C E w
  have wtC := hC.2.1
  have wtE := hE.2.1
  have loCE := minW _ cCE
  have loEC := minW _ cEC
  refine ⟨cCE, by omega, ?_, ?_⟩
  · intro v hv
    have hvc := hC.2.2.1 hv
    have hve := hE.2.2.1 hv
    rw [memSplice]; tauto
  · rw [Finset.disjoint_left]
    intro v hv ho
    rcases (memSplice _ _ _ _).mp hv with hh | hh
    · exact Finset.disjoint_left.mp hC.2.2.2 hh.2 ho
    · exact Finset.disjoint_left.mp hE.2.2.2 hh.2 ho

private theorem factorCount (k n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D A I O : Finset (Fin n)) (p q : Fin k → Fin n)
    (hp : ∀ i, p i ∈ A ∧ p i ∉ D) (hq : ∀ i, q i ∉ A ∧ q i ∉ D)
    (sep : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (minW : ∀ C, cover G C → K ≤ C.sum w) :
    ∃ l r : (↥D.powerset) → Finset (Fin k) → Nat,
      ∀ X Y : Finset (Fin k),
        (Finset.univ.filter (fun C => optimal G w K I O C ∧ pattern p C X ∧
          pattern q C Y)).card = ∑ d, l d X * r d Y := by
  classical
  let L := A \ D
  let dOf (C : Finset (Fin n)) : D.powerset :=
    ⟨C ∩ D, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  let left (d : D.powerset) (X : Finset (Fin k)) :=
    (Finset.univ.filter fun C => optimal G w K I O C ∧ dOf C = d ∧ pattern p C X).image
      fun C => C ∩ L
  let right (d : D.powerset) (Y : Finset (Fin k)) :=
    (Finset.univ.filter fun C => optimal G w K I O C ∧ dOf C = d ∧ pattern q C Y).image
      fun C => C \ L
  refine ⟨fun d X => (left d X).card, fun d Y => (right d Y).card, ?_⟩
  intro X Y
  rw [Finset.card_eq_sum_card_fiberwise (f := dOf) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.card_product]
  apply Finset.card_bij (fun C _ => (C ∩ L, C \ L))
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    obtain ⟨⟨opt, hx, hy⟩, hd⟩ := hC
    simp only [Finset.mem_product, left, right, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨C, ⟨opt, hd, hx⟩, rfl⟩, ⟨C, ⟨opt, hd, hy⟩, rfl⟩⟩
  · intro C _ E _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Finset.ext
    intro v
    have hv₁ := Finset.ext_iff.mp h₁ v
    have hv₂ := Finset.ext_iff.mp h₂ v
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hv₁ hv₂
    tauto
  · rintro ⟨s,t⟩ hst
    simp only [Finset.mem_product, left, right, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hst
    obtain ⟨⟨C, ⟨optC, hdC, hx⟩, rfl⟩, ⟨E, ⟨optE, hdE, hy⟩, rfl⟩⟩ := hst
    have cut := congrArg Subtype.val (hdC.trans hdE.symm)
    have cut' (v : Fin n) (hv : v ∈ D) : v ∉ L := by simp [L, hv]
    refine ⟨splice L C E, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨spliceOptimal sep minW optC optE cut, ?_, ?_⟩, ?_⟩
      · intro i
        have hL : p i ∈ L := Finset.mem_sdiff.mpr (hp i)
        simpa [memSplice, hL] using hx i
      · intro i
        have hL : q i ∉ L := by simp [L, (hq i).1]
        simpa [memSplice, hL] using hy i
      · rw [← hdE]
        apply Subtype.ext
        apply Finset.ext
        intro v
        by_cases hv : v ∈ D
        · simp [dOf, hv, memSplice, cut' v hv]
        · simp [dOf, hv]
    · apply Prod.ext
      · apply Finset.ext
        intro v
        simp only [Finset.mem_inter, memSplice]
        tauto
      · apply Finset.ext
        intro v
        simp only [Finset.mem_sdiff, memSplice]
        tauto

private def times {A : Type*} [AddCommGroup A] (p : Nat) : A →+ A where
  toFun a := p • a
  map_zero' := nsmul_zero p
  map_add' _ _ := nsmul_add _ _ _

private theorem torsionLe {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (p : Nat) (f : A →+ B) (hf : Function.Surjective f) :
    Nat.card (times (A := B) p).ker ≤ Nat.card (times (A := A) p).ker := by
  let a := times (A := A) p
  let b := times (A := B) p
  have hmem (x : a.range) : f x.val ∈ b.range := by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨f y, ?_⟩
    rw [← hy]
    exact (f.map_nsmul _ _).symm
  let g := (f.domRestrict a.range).codRestrict b.range hmem
  have hg : Function.Surjective g := by
    rintro ⟨x, y, rfl⟩
    obtain ⟨z, rfl⟩ := hf y
    refine ⟨⟨a z, z, rfl⟩, Subtype.ext ?_⟩
    exact f.map_nsmul _ _
  let incl : g.ker → f.ker := fun x => ⟨x.val.val,
    congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)⟩
  have hincl : Function.Injective incl := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : f.ker => x.val) h))
  have hle := Nat.card_le_card_of_injective incl hincl
  have ha := AddSubgroup.card_ker_mul_card_range a
  have hb := AddSubgroup.card_ker_mul_card_range b
  have hF := AddSubgroup.card_ker_mul_card_of_surjective hf
  have hG := AddSubgroup.card_ker_mul_card_of_surjective hg
  change Nat.card b.ker ≤ Nat.card a.ker
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := f.ker))
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := b.range))
  calc
    Nat.card b.ker * Nat.card f.ker * Nat.card b.range = Nat.card A := by
      calc
        _ = Nat.card f.ker * (Nat.card b.ker * Nat.card b.range) := by ac_rfl
        _ = _ := by rw [hb, hF]
    _ = Nat.card a.ker * (Nat.card g.ker * Nat.card b.range) := by rw [hG, ha]
    _ ≤ Nat.card a.ker * Nat.card f.ker * Nat.card b.range := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)

private theorem torsionPi {ι : Type*} [Fintype ι] (p b : Nat) (hp : 0 < p) (hb : 0 < b) :
    Nat.card (times (A := ι → ZMod (p*b)) p).ker ≤ p ^ Fintype.card ι := by
  let _ : NeZero (p*b) := ⟨Nat.ne_of_gt (Nat.mul_pos hp hb)⟩
  let f (a : (times (A := ι → ZMod (p*b)) p).ker) (i : ι) : Fin p :=
    ⟨(a.val i).val / b, (Nat.div_lt_iff_lt_mul hb).mpr (ZMod.val_lt _)⟩
  have dvdVal (a : (times (A := ι → ZMod (p*b)) p).ker) (i : ι) : b ∣ (a.val i).val := by
    have hz : p • a.val i = 0 := congrFun (AddMonoidHom.mem_ker.mp a.property) i
    rw [← ZMod.natCast_zmod_val (a.val i), nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hz
    exact Nat.dvd_of_mul_dvd_mul_left hp hz
  have inj : Function.Injective f := by
    intro a c eq
    apply Subtype.ext
    funext i
    apply ZMod.val_injective (p*b)
    have q := congrArg Fin.val (congrFun eq i)
    change (a.val i).val / b = (c.val i).val / b at q
    rw [← Nat.div_mul_cancel (dvdVal a i), ← Nat.div_mul_cancel (dvdVal c i), q]
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective f inj

private theorem valueExpansion {R : Type*} [CommSemiring R] {α : Type*} [DecidableEq α]
    (X : Finset α) : (3 : R) ^ X.card = ∑ S ∈ X.powerset, (2 : R) ^ S.card := by
  have h : (2 : R) + 1 = 3 := by norm_num
  simpa [h] using (Finset.prod_add_one (R := R) (f := fun _ : α => (2 : R)) X)

private def basisTerm {α R : Type*} [DecidableEq α] [Zero R]
    (S : Finset α) (a : R) (X : Finset α) : R := if S ⊆ X then a else 0

private theorem evalSum {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (f : Finset α → R) (X : Finset α) :
    (∑ S, basisTerm S (f S) X) = ∑ S ∈ X.powerset, f S := by
  simp only [basisTerm, ← Finset.sum_filter]
  congr 1
  ext S
  simp [Finset.mem_powerset]

private theorem basisInjective {α R : Type*} [Fintype α] [DecidableEq α] [AddCommGroup R] :
    Function.Injective (fun f : Finset α → R => fun X => ∑ S, basisTerm S (f S) X) := by
  intro f g h
  funext X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have hX := congrFun h X
    dsimp only at hX
    rw [evalSum, evalSum] at hX
    have hm : X ∈ X.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    have hprev : (∑ S ∈ X.powerset.erase X, f S) = ∑ S ∈ X.powerset.erase X, g S := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨hn, hmS⟩ := Finset.mem_erase.mp hS
      exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hmS, hn⟩)
    rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm, hprev] at hX
    exact add_left_cancel hX

private theorem spanTerms {α R : Type*} [DecidableEq α] [CommRing R]
    (U : AddSubgroup (Finset α → R))
    (hc : ∀ Y : Finset α, (fun X : Finset α => (3 : R) ^ (X ∩ Y).card) ∈ U) :
    ∀ S : Finset α, basisTerm S ((2 : R) ^ S.card) ∈ U := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let term (T : Finset α) : Finset α → R := basisTerm T ((2 : R) ^ T.card)
    have col : (∑ T ∈ S.powerset, term T) = fun X : Finset α => (3 : R) ^ (X ∩ S).card := by
      funext X
      rw [Finset.sum_apply, valueExpansion]
      simp only [term, basisTerm, ← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      tauto
    have hs : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    have prev : (∑ T ∈ S.powerset.erase S, term T) ∈ U := sum_mem fun T hT =>
      ih T (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2,
        (Finset.mem_erase.mp hT).1⟩)
    have h := U.sub_mem (col ▸ hc S) prev
    rw [← Finset.sum_erase_add _ _ hs, add_sub_cancel_left] at h
    exact h

private theorem modularRank {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    (p b : Nat) (hp : 1 < p) (hb : 0 < b) (survives : Finset (Finset α))
    (l r : ι → Finset α → ZMod (p*b))
    (fact : ∀ X Y, (3 : ZMod (p*b)) ^ (X ∩ Y).card = ∑ d, r d Y * l d X)
    (good : ∀ S ∈ survives, ∃ z : ZMod (p*b), z * 2 ^ S.card = b) :
    survives.card ≤ Fintype.card ι := by
  let _ : NeZero (p*b) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hb)⟩
  let f : (ι → ZMod (p*b)) →+ (Finset α → ZMod (p*b)) :=
    { toFun := fun a X => ∑ d, a d * l d X
      map_zero' := by ext X; simp
      map_add' := by intro a c; ext X; simp [add_mul, Finset.sum_add_distrib] }
  have hbasis (S : survives) : basisTerm S.val (b : ZMod (p*b)) ∈ f.range := by
    have hc (Y : Finset α) : (fun X => (3 : ZMod (p*b)) ^ (X ∩ Y).card) ∈ f.range :=
      ⟨fun d => r d Y, funext fun X => (fact X Y).symm⟩
    obtain ⟨z, hz⟩ := good _ S.property
    have hm := f.range.nsmul_mem (spanTerms f.range hc S.val) z.val
    convert hm using 1
    funext X
    by_cases hSX : S.val ⊆ X
    · simp [basisTerm, hSX, nsmul_eq_mul, hz]
    · simp [basisTerm, hSX]
  let coeff (a : survives → Fin p) (S : Finset α) : ZMod (p*b) :=
    if hS : S ∈ survives then ((a ⟨S,hS⟩).val * b : Nat) else 0
  let vector (a : survives → Fin p) : Finset α → ZMod (p*b) :=
    ∑ S, basisTerm S (coeff a S)
  have vrange (a : survives → Fin p) : vector a ∈ f.range := by
    change (∑ S, basisTerm S (coeff a S)) ∈ f.range
    apply sum_mem
    intro S _
    by_cases hS : S ∈ survives
    · have hm := f.range.nsmul_mem (hbasis ⟨S,hS⟩) (a ⟨S,hS⟩).val
      convert hm using 1
      funext X
      by_cases hSX : S ⊆ X <;> simp [coeff, basisTerm, hS, hSX, nsmul_eq_mul]
    · have eq : basisTerm S (coeff a S) = 0 := by funext X; simp [basisTerm, coeff, hS]
      rw [eq]
      exact f.range.zero_mem
  have vz (a : survives → Fin p) : (times (A := f.range) p) ⟨vector a, vrange a⟩ = 0 := by
    apply Subtype.ext
    funext X
    change p • vector a X = 0
    simp only [vector, Finset.sum_apply, nsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hS : S ∈ survives <;> by_cases hSX : S ⊆ X <;>
      simp [basisTerm, coeff, hS, hSX]
    rw [show (p : ZMod (p*b)) * ((a ⟨S,hS⟩).val * b) =
      ((p*b : Nat) : ZMod (p*b)) * (a ⟨S,hS⟩).val by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  let inj (a : survives → Fin p) : (times (A := f.range) p).ker :=
    ⟨⟨vector a, vrange a⟩, AddMonoidHom.mem_ker.mpr (vz a)⟩
  have hi : Function.Injective inj := by
    intro a c eq
    have hv : vector a = vector c := congrArg (fun v => v.val.val) eq
    have hEval : (fun X => ∑ S, basisTerm S (coeff a S) X) =
        (fun X => ∑ S, basisTerm S (coeff c S) X) := by
      funext X
      simpa only [vector, Finset.sum_apply] using congrFun hv X
    have hc : coeff a = coeff c := basisInjective hEval
    funext S
    have h := congrArg ZMod.val (congrFun hc S.val)
    have lt (d : survives → Fin p) : (d S).val * b < p*b :=
      Nat.mul_lt_mul_of_pos_right (d S).isLt hb
    simp only [coeff, S.property, ↓reduceDIte, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt a), Nat.mod_eq_of_lt (lt c)] at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hb h)
  have low := Nat.card_le_card_of_injective inj hi
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at low
  exact (Nat.pow_le_pow_iff_right hp).mp
    (low.trans ((torsionLe p f.rangeRestrict f.rangeRestrict_surjective).trans (torsionPi p b (by omega) hb)))

private abbrev Vert (h k : Nat) (L R : Type) := Fin h ⊕ ((Fin k ⊕ L) ⊕ (Fin k ⊕ R))

private def sideWeight {h k : Nat} {L : Type} (code : L → Finset (Fin h))
    (ports : L → Finset (Fin k)) : (Fin k ⊕ L) → Nat :=
  Sum.elim (fun _ => 1) (fun x => 1 + (code x).card + (ports x).card)

private def graphWeight {h k : Nat} {L R : Type} (cL : L → Finset (Fin h))
    (cR : R → Finset (Fin h)) (pL : L → Finset (Fin k)) (pR : R → Finset (Fin k)) :
    Vert h k L R → Nat := Sum.elim (fun _ => 2) (Sum.elim (sideWeight cL pL) (sideWeight cR pR))

private def graphEdge {h k : Nat} {L R : Type} (cL : L → Finset (Fin h))
    (cR : R → Finset (Fin h)) (pL : L → Finset (Fin k)) (pR : R → Finset (Fin k)) :
    Vert h k L R → Vert h k L R → Prop
  | .inl i, .inr (.inl (.inr l)) => i ∈ cL l
  | .inl i, .inr (.inr (.inr r)) => i ∈ cR r
  | .inr (.inl (.inl i)), .inr (.inl (.inr l)) => i ∈ pL l
  | .inr (.inr (.inl i)), .inr (.inr (.inr r)) => i ∈ pR r
  | .inr (.inl (.inr l)), .inr (.inl (.inr l')) => l ≠ l'
  | .inr (.inr (.inr r)), .inr (.inr (.inr r')) => r ≠ r'
  | _, _ => False

private def goodSide {h k : Nat} {L : Type} (code : L → Finset (Fin h))
    (ports : L → Finset (Fin k)) (d : Finset (Fin h)) (T : Finset (Fin k ⊕ L)) : Prop :=
  (∀ x ∈ T.toRight, code x ⊆ d ∧ T.toLeft ⊆ (ports x)ᶜ) ∧
    ∀ x ∈ T.toRight, ∀ y ∈ T.toRight, x = y

private theorem sideOpt {h k : Nat} {L : Type} (code : L → Finset (Fin h))
    (ports : L → Finset (Fin k)) (d : Finset (Fin h)) (T : Finset (Fin k ⊕ L))
    (ok : goodSide code ports d T) : T.sum (sideWeight code ports) ≤ 1 + d.card + k ∧
      (T.sum (sideWeight code ports) = 1 + d.card + k ↔
        ∃ x, code x = d ∧ T = (ports x)ᶜ.disjSum {x}) := by
  classical
  have score : T.sum (sideWeight code ports) = T.toLeft.card +
      ∑ x ∈ T.toRight, (1 + (code x).card + (ports x).card) := by
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp [sideWeight]
  by_cases hempty : T.toRight = ∅
  · have hc := Fintype.card_fin k ▸ Finset.card_le_univ T.toLeft
    rw [score, hempty, Finset.sum_empty, add_zero]
    refine ⟨by omega, ?_⟩
    constructor
    · omega
    · rintro ⟨x, _, hx⟩
      have he := congrArg Finset.toRight hx
      simp [hempty] at he
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have singleton : T.toRight = {x} := by
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨fun hy => ok.2 y hy x hx, fun e => e.symm ▸ hx⟩
    have score' : T.sum (sideWeight code ports) = T.toLeft.card +
        (1 + (code x).card + (ports x).card) := by rw [score, singleton, Finset.sum_singleton]
    have hcode := (ok.1 x hx).1
    have hports := (ok.1 x hx).2
    have cl := Finset.card_le_card hcode
    have pl := Finset.card_le_card hports
    have pcs : (ports x).card + (ports x)ᶜ.card = k := by simp [Finset.card_add_card_compl]
    refine ⟨by omega, ?_⟩
    constructor
    · intro eq
      have cEq := Finset.eq_of_subset_of_card_le hcode (by omega)
      have pEq := Finset.eq_of_subset_of_card_le hports (by omega)
      exact ⟨x, cEq, Finset.eq_disjSum_iff.mpr ⟨pEq, singleton⟩⟩
    · rintro ⟨y, hyc, hyt⟩
      have py : (ports y).card + (ports y)ᶜ.card = k := by simp [Finset.card_add_card_compl]
      rw [hyt]
      simp [sideWeight, hyc]
      omega

private theorem graphOpt {h k : Nat} {L R : Type} (cL : L → Finset (Fin h))
    (cR : R → Finset (Fin h)) (pL : L → Finset (Fin k)) (pR : R → Finset (Fin k))
    (T : Finset (Vert h k L R))
    (ind : ∀ a b, graphEdge cL cR pL pR a b → ¬ (a ∈ T ∧ b ∈ T)) :
    T.sum (graphWeight cL cR pL pR) ≤ 2 * (h + k + 1) ∧
    (T.sum (graphWeight cL cR pL pR) = 2 * (h + k + 1) ↔
      ∃ l r, cL l = cR r ∧ T = (cL l)ᶜ.disjSum
        (((pL l)ᶜ.disjSum {l}).disjSum ((pR r)ᶜ.disjSum {r}))) := by
  let d := T.toLeftᶜ
  let a := T.toRight.toLeft
  let b := T.toRight.toRight
  have ha : goodSide cL pL d a := by
    constructor
    · intro l hl
      have hl' : Sum.inr (Sum.inl (Sum.inr l)) ∈ T := by simpa [a] using hl
      constructor
      · intro i hi
        exact Finset.mem_compl.mpr (fun hh => ind (.inl i) (.inr (.inl (.inr l))) hi
          ⟨Finset.mem_toLeft.mp hh, hl'⟩)
      · intro i hi
        have hi' : Sum.inr (Sum.inl (Sum.inl i)) ∈ T := by simpa [a] using hi
        exact Finset.mem_compl.mpr (fun hh => ind (.inr (.inl (.inl i))) (.inr (.inl (.inr l))) hh
          ⟨hi', hl'⟩)
    · intro l hl l' hl'
      by_contra hn
      exact ind (.inr (.inl (.inr l))) (.inr (.inl (.inr l'))) hn
        ⟨by simpa [a] using hl, by simpa [a] using hl'⟩
  have hb : goodSide cR pR d b := by
    constructor
    · intro r hr
      have hr' : Sum.inr (Sum.inr (Sum.inr r)) ∈ T := by simpa [b] using hr
      constructor
      · intro i hi
        exact Finset.mem_compl.mpr (fun hh => ind (.inl i) (.inr (.inr (.inr r))) hi
          ⟨Finset.mem_toLeft.mp hh, hr'⟩)
      · intro i hi
        have hi' : Sum.inr (Sum.inr (Sum.inl i)) ∈ T := by simpa [b] using hi
        exact Finset.mem_compl.mpr (fun hh => ind (.inr (.inr (.inl i))) (.inr (.inr (.inr r))) hh
          ⟨hi', hr'⟩)
    · intro r hr r' hr'
      by_contra hn
      exact ind (.inr (.inr (.inr r))) (.inr (.inr (.inr r'))) hn
        ⟨by simpa [b] using hr, by simpa [b] using hr'⟩
  have hd : T.toLeft.card + d.card = h := by simp [d, Finset.card_add_card_compl]
  have wt : T.sum (graphWeight cL cR pL pR) = 2 * T.toLeft.card +
      (a.sum (sideWeight cL pL) + b.sum (sideWeight cR pR)) := by
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
    change (T.toLeft.sum fun _ => 2) + _ = _
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp [a, b, graphWeight, Nat.mul_comm]
  obtain ⟨aLe, aEq⟩ := sideOpt _ _ _ _ ha
  obtain ⟨bLe, bEq⟩ := sideOpt _ _ _ _ hb
  refine ⟨by omega, ?_⟩
  constructor
  · intro eq
    obtain ⟨l, hlc, hla⟩ := aEq.mp (by omega)
    obtain ⟨r, hrc, hrb⟩ := bEq.mp (by omega)
    refine ⟨l, r, hlc.trans hrc.symm, Finset.eq_disjSum_iff.mpr ⟨?_, ?_⟩⟩
    · simp [hlc, d]
    · exact Finset.eq_disjSum_iff.mpr ⟨hla, hrb⟩
  · rintro ⟨l, r, hcode, ht⟩
    have hdl : cL l = d := by simp [d, ht]
    have hla : a = (pL l)ᶜ.disjSum {l} := by simp [a, ht]
    have hrb : b = (pR r)ᶜ.disjSum {r} := by simp [b, ht]
    have wta := aEq.mpr ⟨l, hdl, hla⟩
    have wtb := bEq.mpr ⟨r, hcode.symm.trans hdl, hrb⟩
    omega

private def chosen {h k : Nat} {L R : Type} (cL : L → Finset (Fin h))
    (pL : L → Finset (Fin k)) (pR : R → Finset (Fin k)) (l : L) (r : R) :
    Finset (Vert h k L R) :=
  (cL l)ᶜ.disjSum (((pL l)ᶜ.disjSum {l}).disjSum ((pR r)ᶜ.disjSum {r}))

private theorem chosenInd {h k : Nat} {L R : Type} (cL : L → Finset (Fin h))
    (cR : R → Finset (Fin h)) (pL : L → Finset (Fin k)) (pR : R → Finset (Fin k))
    (l : L) (r : R) (eq : cL l = cR r) :
    ∀ a b, graphEdge cL cR pL pR a b → ¬ (a ∈ chosen cL pL pR l r ∧ b ∈ chosen cL pL pR l r) := by
  classical
  intro a b
  rcases a with i | ((i | x) | (i | x)) <;>
    rcases b with j | ((j | y) | (j | y)) <;>
    simp [graphEdge, chosen, Finset.mem_compl, eq] <;>
    grind

private theorem chosenInj {h k : Nat} {L R : Type} (cL : L → Finset (Fin h))
    (pL : L → Finset (Fin k)) (pR : R → Finset (Fin k)) :
    Function.Injective (fun v : L × R => chosen cL pL pR v.1 v.2) := by
  intro a b he
  apply Prod.ext
  · have h := congrArg (fun t => t.toRight.toLeft.toRight) he
    simpa [chosen] using h
  · have h := congrArg (fun t => t.toRight.toRight.toRight) he
    simpa [chosen] using h

private theorem realize {h k : Nat} {L R : Type} [Fintype L] [Fintype R]
    (cL : L → Finset (Fin h)) (cR : R → Finset (Fin h))
    (pL : L → Finset (Fin k)) (pR : R → Finset (Fin k))
    (exist : ∃ l r, cL l = cR r) :
    ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
      (D A : Finset (Fin n)) (p q : Fin k → Fin n),
      D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ i, q i ∉ A ∧ q i ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
      (∃ C, cover G C ∧ C.sum w = K) ∧ (∀ C, cover G C → K ≤ C.sum w) ∧
      ∀ X Y : Finset (Fin k),
        (Finset.univ.filter (fun C => cover G C ∧ C.sum w = K ∧
          pattern p C X ∧ pattern q C Y)).card =
        (Finset.univ.filter (fun lr : L × R => cL lr.1 = cR lr.2 ∧ pL lr.1 = X ∧ pR lr.2 = Y)).card := by
  classical
  let V := Vert h k L R
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let ED := graphEdge cL cR pL pR
  let W := graphWeight cL cR pL pR
  let G : Finset (Fin n × Fin n) := Finset.univ.filter (fun a => ED (e.symm a.1) (e.symm a.2))
  have gMem (ab : Fin n × Fin n) : ab ∈ G ↔ ED (e.symm ab.1) (e.symm ab.2) :=
    ⟨fun he => (Finset.mem_filter.mp he).2, fun he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  let w (a : Fin n) := W (e.symm a)
  let D : Finset (Fin n) := Finset.univ.map ((Function.Embedding.inl : Fin h ↪ V).trans e.toEmbedding)
  let A : Finset (Fin n) := Finset.univ.map
    ((Function.Embedding.inl : (Fin k ⊕ L) ↪ (Fin k ⊕ L) ⊕ (Fin k ⊕ R)).trans
      (Function.Embedding.inr.trans e.toEmbedding))
  let p (i : Fin k) := e (.inr (.inl (.inl i)))
  let q (i : Fin k) := e (.inr (.inr (.inl i)))
  have dMem (a : V) : e a ∈ D ↔ ∃ i : Fin h, Sum.inl i = a := by
    simp [D, Finset.mem_map]
  have aMem (a : V) : e a ∈ A ↔ ∃ s : Fin k ⊕ L, Sum.inr (Sum.inl s) = a := by
    simp [A, Finset.mem_map]
  let toInd (C : Finset (Fin n)) : Finset V := Cᶜ.map e.symm.toEmbedding
  let toCover (T : Finset V) : Finset (Fin n) := (T.map e.toEmbedding)ᶜ
  have iMem (C : Finset (Fin n)) (a : V) : a ∈ toInd C ↔ e a ∉ C := by
    simp [toInd, Finset.mem_map_equiv]
  have cMem (T : Finset V) (a : V) : e a ∈ toCover T ↔ a ∉ T := by
    simp [toCover]
  have pMem (a : L) (b : R) (i : Fin k) : p i ∈ toCover (chosen cL pL pR a b) ↔ i ∈ pL a := by
    unfold p
    rw [cMem]
    have hh : Sum.inr (Sum.inl (Sum.inl i)) ∈ chosen cL pL pR a b ↔ i ∈ (pL a)ᶜ :=
      Finset.inr_mem_disjSum.trans (Finset.inl_mem_disjSum.trans Finset.inl_mem_disjSum)
    rw [hh, Finset.mem_compl, not_not]
  have qMem (a : L) (b : R) (i : Fin k) : q i ∈ toCover (chosen cL pL pR a b) ↔ i ∈ pR b := by
    unfold q
    rw [cMem]
    have hh : Sum.inr (Sum.inr (Sum.inl i)) ∈ chosen cL pL pR a b ↔ i ∈ (pR b)ᶜ :=
      Finset.inr_mem_disjSum.trans (Finset.inr_mem_disjSum.trans Finset.inl_mem_disjSum)
    rw [hh, Finset.mem_compl, not_not]
  have leftInv (C : Finset (Fin n)) : toCover (toInd C) = C := by
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    simp [iMem, cMem]
  have rightInv (T : Finset V) : toInd (toCover T) = T := by
    ext a
    simp [iMem, cMem]
  have cov (C : Finset (Fin n)) : cover G C ↔ ∀ a b, ED a b → ¬ (a ∈ toInd C ∧ b ∈ toInd C) := by
    constructor
    · intro H a b he
      have he' : (e a, e b) ∈ G := (gMem _).mpr (by simpa only [Equiv.symm_apply_apply] using he)
      have hc := H (e a, e b) he'
      rw [iMem, iMem]
      exact fun hn => hc.elim hn.1 hn.2
    · intro H ab he
      have he' := H _ _ ((gMem _).mp he)
      rw [iMem, iMem, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he'
      tauto
  let target := 2 * (h + k + 1)
  let tot := (Finset.univ : Finset (Fin n)).sum w
  let K := tot - target
  have part (C : Finset (Fin n)) : C.sum w + (toInd C).sum W = tot := by
    change C.sum w + (Cᶜ.map e.symm.toEmbedding).sum W = tot
    rw [Finset.sum_map]
    exact Finset.sum_add_sum_compl C w
  obtain ⟨l, r, hcode⟩ := exist
  let C₀ := toCover (chosen cL pL pR l r)
  have i₀ : toInd C₀ = chosen cL pL pR l r := rightInv _
  have c₀ : cover G C₀ := (cov _).mpr (i₀.symm ▸ chosenInd _ _ _ _ _ _ hcode)
  have t₀ : (toInd C₀).sum W = target := (graphOpt _ _ _ _ _ ((cov _).mp c₀)).2.mpr
    ⟨l, r, hcode, i₀⟩
  have part₀ := part C₀
  have tLe : target ≤ tot := by omega
  have wtIff (C : Finset (Fin n)) : C.sum w = K ↔ (toInd C).sum W = target := by
    have hc := part C
    dsimp [K]
    omega
  refine ⟨n, K, G, w, D, A, p, q, ?_, ?_, ?_, ?_, ?_, ?_, ⟨C₀, c₀, (wtIff _).mpr t₀⟩, ?_, ?_⟩
  · simp [D]
  · intro i j hij
    exact Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (e.injective hij)))
  · intro i j hij
    exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (e.injective hij)))
  · intro i; simp [p, aMem, dMem]
  · intro i; simp [q, aMem, dMem]
  · intro ab he hn₁ hn₂
    obtain ⟨a, ha⟩ := e.surjective ab.1
    obtain ⟨b, hb⟩ := e.surjective ab.2
    rw [← ha] at hn₁ ⊢
    rw [← hb] at hn₂ ⊢
    have hh : ED a b := by rw [gMem, ← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he; exact he
    rcases a with i | ((i | x) | (i | x)) <;>
      rcases b with j | ((j | y) | (j | y)) <;>
      simp [dMem, aMem, ED, graphEdge] at hn₁ hn₂ hh ⊢
  · intro C hC
    have lo := (graphOpt _ _ _ _ _ ((cov _).mp hC)).1
    have hpart := part C
    change (toInd C).sum W ≤ target at lo
    dsimp [K]
    omega
  · intro X Y
    symm
    apply Finset.card_bij (fun lr _ => toCover (chosen cL pL pR lr.1 lr.2))
    · rintro ⟨a,b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      obtain ⟨hcode', hpa, hpb⟩ := h
      have hi := chosenInd cL cR pL pR a b hcode'
      refine ⟨(cov _).mpr ?_, (wtIff _).mpr ?_, ?_, ?_⟩
      · simpa only [rightInv] using hi
      · rw [rightInv]
        exact (graphOpt _ _ _ _ _ hi).2.mpr ⟨a, b, hcode', rfl⟩
      · intro i
        rw [pMem, hpa]
      · intro i
        rw [qMem, hpb]
    · intro a _ b _ eq
      apply chosenInj cL pL pR
      simpa only [rightInv] using congrArg toInd eq
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨co, we, hx, hy⟩ := hC
      obtain ⟨a, b, hcode', eq⟩ := (graphOpt _ _ _ _ _ ((cov _).mp co)).2.mp ((wtIff _).mp we)
      change toInd C = chosen cL pL pR a b at eq
      have eq' : C = toCover (chosen cL pL pR a b) := by rw [← eq, leftInv]
      refine ⟨(a,b), ?_, eq'.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hcode', Finset.ext ?_, Finset.ext ?_⟩
      · intro i
        have hi := (hx i).symm
        rw [eq', pMem] at hi
        exact hi
      · intro i
        have hi := (hy i).symm
        rw [eq', qMem] at hi
        exact hi

private def feasible (k h M : Nat) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D A I O : Finset (Fin n)) (p q : Fin k → Fin n),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ i, q i ∉ A ∧ q i ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    (∃ C, cover G C ∧ C.sum w = K) ∧ (∀ C, cover G C → K ≤ C.sum w) ∧
    ∀ X Y : Finset (Fin k), ((Finset.univ.filter (fun C : Finset (Fin n) =>
      cover G C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧ pattern p C X ∧ pattern q C Y)).card) % M =
      3 ^ (X ∩ Y).card % M

private noncomputable def retained (k M : Nat) : Finset (Finset (Fin k)) :=
  if M = 2 ^ Nat.log2 M then Finset.univ.filter (fun S => S.card < Nat.log2 M) else Finset.univ

private theorem cardRetained (k M : Nat) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (retained k M).card =
    if M = 2 ^ Nat.log2 M then (Finset.univ.filter (fun S : Finset (Fin k) => S.card < Nat.log2 M)).card
    else 2 ^ k := by
  by_cases e : M = 2 ^ Nat.log2 M
  · rw [retained, ite_eq_left e, ite_eq_left e]
    congr 1
    ext S
    simp only [Finset.mem_filter]
  · rw [retained, ite_eq_right e, ite_eq_right e, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private theorem retainedEmpty (k M : Nat) (hM : 2 ≤ M) : ∅ ∈ retained k M := by
  by_cases e : M = 2 ^ Nat.log2 M
  · have hl : 0 < Nat.log2 M := by
      by_contra! hh
      have hh' : Nat.log2 M = 0 := by omega
      rw [hh', pow_zero] at e
      omega
    rw [retained, ite_eq_left e]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hl⟩
  · simp [retained, e]

private theorem retainedExpansion (k M : Nat) (X Y : Finset (Fin k)) :
    (∑ S ∈ (retained k M).filter (fun S => S ⊆ X ∩ Y), 2 ^ S.card) % M = 3 ^ (X ∩ Y).card % M := by
  rw [← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, valueExpansion]
  have hsub : (retained k M).filter (fun S => S ⊆ X ∩ Y) ⊆ (X ∩ Y).powerset :=
    fun _ hs => Finset.mem_powerset.mpr (Finset.mem_filter.mp hs).2
  apply Finset.sum_subset hsub
  intro S sm sn
  have sn' : S ∉ retained k M := fun hh => sn (Finset.mem_filter.mpr ⟨hh, Finset.mem_powerset.mp sm⟩)
  by_cases hp : M = 2 ^ Nat.log2 M
  · have hle : Nat.log2 M ≤ S.card := by
      rw [retained, ite_eq_left hp] at sn'
      simpa using sn'
    have hd : M ∣ 2 ^ S.card := hp.symm ▸ Nat.pow_dvd_pow 2 hle
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff _ M).mpr hd
  · exact False.elim (sn' (by simp [retained, hp]))

private theorem lower (k h M : Nat) (hM : 2 ≤ M) (hex : feasible k h M) :
    (retained k M).card ≤ 2 ^ h := by
  obtain ⟨n, K, G, w, D, A, I, O, p, q, hD, _, _, hp, hq, sep, _, minW, count⟩ := hex
  obtain ⟨l, r, fact⟩ := factorCount k n K G w D A I O p q hp hq sep minW
  have factM (m : Nat) (hm : m ∣ M) (X Y : Finset (Fin k)) :
      (3 : ZMod m) ^ (X ∩ Y).card = ∑ d, (r d Y : ZMod m) * (l d X : ZMod m) := by
    have hM' (X Y : Finset (Fin k)) : (∑ d, l d X * r d Y) % M = 3 ^ (X ∩ Y).card % M := by
      rw [← fact X Y]
      convert count X Y using 1
      · congr 2
        ext C
        simp only [Finset.mem_filter, optimal, and_assoc]
      · congr 3
        ext i
        simp only [Finset.mem_inter]
    have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hM' X Y)
    have eq := congrArg (ZMod.castHom hm (ZMod m)) he
    change ZMod.castHom hm (ZMod m) ((∑ d, l d X * r d Y : Nat) : ZMod M) =
      ZMod.castHom hm (ZMod m) ((3 ^ (X ∩ Y).card : Nat) : ZMod M) at eq
    rw [map_natCast, map_natCast] at eq
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using eq.symm
  have cardD : Fintype.card ↥D.powerset = 2 ^ D.card := by rw [Fintype.card_coe, Finset.card_powerset]
  refine le_trans ?_ (show Fintype.card ↥D.powerset ≤ 2 ^ h by
    rw [cardD]; exact Nat.pow_le_pow_right (by decide) hD)
  by_cases mp : M = 2 ^ Nat.log2 M
  · cases he : Nat.log2 M with
    | zero => simp [he] at mp; omega
    | succ d =>
      let b := 2 ^ d
      have mEq : M = 2 * b := by simpa [he, b, pow_succ'] using mp
      apply modularRank 2 b (by decide) (by dsimp [b]; positivity) (retained k M)
        (fun i X => l i X) (fun i Y => r i Y) (factM _ (mEq ▸ dvd_refl M))
      intro S hs
      rw [retained, ite_eq_left mp] at hs
      have hh : S.card < Nat.log2 M := (Finset.mem_filter.mp hs).2
      rw [he] at hh
      have hle : S.card ≤ d := Nat.lt_succ_iff.mp hh
      obtain ⟨a, ha⟩ := Nat.pow_dvd_pow 2 hle
      refine ⟨(a : Nat), ?_⟩
      have eq : a * 2 ^ S.card = b := by simpa [b, mul_comm] using ha.symm
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun x : Nat => (x : ZMod (2*b))) eq
  · have notpow : ¬ ∃ d : Nat, M = 2 ^ d := by
      rintro ⟨d, eq⟩
      apply mp
      rw [eq, Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
    obtain ⟨p, hp, pdvd, odd⟩ := (Nat.eq_two_pow_or_exists_odd_prime_and_dvd M).resolve_left notpow
    have pf : Nat.Prime (p * 1) := by simpa using hp
    let _ : Fact (Nat.Prime (p * 1)) := ⟨pf⟩
    apply modularRank p 1 hp.one_lt (by decide) (retained k M)
      (fun i X => l i X) (fun i Y => r i Y) (factM _ (by simpa using pdvd))
    have twoNZ : (2 : ZMod (p * 1)) ≠ 0 := by
      intro eq
      have dvd : p ∣ 2 := by
        simpa using (ZMod.natCast_eq_zero_iff 2 (p * 1)).mp eq
      have peq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dvd
      exact (by decide : ¬ Odd (2 : Nat)) (peq ▸ odd)
    intro S _
    exact ⟨(2 ^ S.card)⁻¹, by simpa only [Nat.cast_one] using inv_mul_cancel₀ (pow_ne_zero S.card twoNZ)⟩

private def LeftSel {k : Nat} (B : Finset (Finset (Fin k))) :=
  Σ s : B, {x : Finset (Fin k) // s.val ⊆ x} × Fin (2 ^ s.val.card)

private def RightSel {k : Nat} (B : Finset (Finset (Fin k))) :=
  Σ s : B, {x : Finset (Fin k) // s.val ⊆ x}

private noncomputable instance {k : Nat} (B : Finset (Finset (Fin k))) : Fintype (LeftSel B) :=
  inferInstanceAs (Fintype (Σ s : B, {x : Finset (Fin k) // s.val ⊆ x} × Fin (2 ^ s.val.card)))

private noncomputable instance {k : Nat} (B : Finset (Finset (Fin k))) : Fintype (RightSel B) :=
  inferInstanceAs (Fintype (Σ s : B, {x : Finset (Fin k) // s.val ⊆ x}))

private theorem selectorCounts {k : Nat} (B : Finset (Finset (Fin k))) (X Y : Finset (Fin k)) :
    (Finset.univ.filter (fun lr : LeftSel B × RightSel B =>
      lr.1.1 = lr.2.1 ∧ lr.1.2.1.val = X ∧ lr.2.2.val = Y)).card =
    ∑ S ∈ B.filter (fun S => S ⊆ X ∩ Y), 2 ^ S.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun lr => (lr.1.1 : Finset (Fin k))) (t := B)
    (fun lr _ => lr.1.1.property), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  let s : B := ⟨S, hS⟩
  by_cases incl : S ⊆ X ∩ Y
  · rw [ite_eq_left incl, ← Fintype.card_fin (2 ^ S.card), ← Finset.card_univ]
    have hx : S ⊆ X := incl.trans Finset.inter_subset_left
    have hy : S ⊆ Y := incl.trans Finset.inter_subset_right
    symm
    apply Finset.card_bij (fun i _ => ((⟨s, ⟨⟨X,hx⟩,i⟩⟩ : LeftSel B), (⟨s, ⟨Y,hy⟩⟩ : RightSel B)))
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl⟩, rfl⟩
    · intro a _ b _ eq
      have hg := congrArg Prod.fst eq
      cases hg
      rfl
    · rintro ⟨⟨t, ⟨u,i⟩⟩, ⟨v,j⟩⟩ hm
      obtain ⟨hf, es⟩ := Finset.mem_filter.mp hm
      obtain ⟨eq, ex, ey⟩ := (Finset.mem_filter.mp hf).2
      change t = v at eq
      have ets : t = s := Subtype.ext es
      subst v
      subst t
      have eu : u = (⟨X,hx⟩ : {x : Finset (Fin k) // s.val ⊆ x}) := Subtype.ext ex
      have ej : j = (⟨Y,hy⟩ : {x : Finset (Fin k) // s.val ⊆ x}) := Subtype.ext ey
      subst u
      subst j
      exact ⟨i, Finset.mem_univ _, rfl⟩
  · rw [ite_eq_right incl, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨⟨t, ⟨u,i⟩⟩, ⟨v,j⟩⟩ hm
    obtain ⟨hf, es⟩ := Finset.mem_filter.mp hm
    obtain ⟨eq, ex, ey⟩ := (Finset.mem_filter.mp hf).2
    apply incl
    apply Finset.subset_inter
    · rw [← es, ← ex]
      exact u.property
    · rw [← es, eq, ← ey]
      exact j.property

private theorem upper (k h M : Nat) (hM : 2 ≤ M) (le : (retained k M).card ≤ 2 ^ h) :
    feasible k h M := by
  let B := retained k M
  have size : Fintype.card B ≤ Fintype.card (Finset (Fin h)) := by
    simpa [Fintype.card_finset] using le
  let code : B ↪ Finset (Fin h) := (Fintype.equivFin B).toEmbedding.trans
    ((Fin.castLEEmb size).trans (Fintype.equivFin (Finset (Fin h))).symm.toEmbedding)
  let cL (l : LeftSel B) := code l.1
  let cR (r : RightSel B) := code r.1
  let pL (l : LeftSel B) := l.2.1.val
  let pR (r : RightSel B) := r.2.val
  let s : B := ⟨∅, retainedEmpty k M hM⟩
  have hex : ∃ l r, cL l = cR r :=
    ⟨⟨s, ⟨⟨∅, Finset.empty_subset _⟩, ⟨0, by simp [s]⟩⟩⟩, ⟨s, ⟨∅, Finset.empty_subset _⟩⟩, rfl⟩
  obtain ⟨n, K, G, w, D, A, p, q, hD, hpj, hqj, hp, hq, sep, ex, min, ct⟩ := realize cL cR pL pR hex
  refine ⟨n, K, G, w, D, A, ∅, ∅, p, q, hD, hpj, hqj, hp, hq, sep, ex, min, ?_⟩
  intro X Y
  have c := ct X Y
  have cn := selectorCounts B X Y
  rw [show (Finset.univ.filter (fun lr : LeftSel B × RightSel B =>
      cL lr.1 = cR lr.2 ∧ pL lr.1 = X ∧ pR lr.2 = Y)) =
    Finset.univ.filter (fun lr : LeftSel B × RightSel B =>
      lr.1.1 = lr.2.1 ∧ lr.1.2.1.val = X ∧ lr.2.2.val = Y) from by
        ext lr; simp [cL, cR, pL, pR, code.injective.eq_iff]] at c
  have hh := retainedExpansion k M X Y
  change (∑ S ∈ B.filter (fun S => S ⊆ X ∩ Y), 2 ^ S.card) % M = _ at hh
  rw [← cn, ← c] at hh
  convert hh using 1
  · congr 2
    ext C
    simp only [Finset.mem_filter, Finset.empty_subset, Finset.disjoint_empty_right, true_and]
  · congr 3
    ext i
    simp only [Finset.mem_inter]

end PEqualNP.Outside.L_lib_1585

theorem PEqualNP.Outside.L_lib_1585 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k h M : Nat), 2 ≤ M →
let B := Finset (Fin k)
let V := Fin k × Fin 8
let edge := fun (C : Finset V) (i : Fin k) (x y : Fin 8) =>
  (i,x) ∈ C ∨ (i,y) ∈ C
let physical := fun (C : Finset V) (X Y : B) =>
  (∀ i, edge C i 0 1 ∧ edge C i 2 3 ∧ edge C i 4 5 ∧ edge C i 6 7 ∧
    edge C i 0 4 ∧ edge C i 2 4 ∧ edge C i 5 6) ∧
  (∀ i, i ∈ X ↔ (i,0) ∈ C) ∧ (∀ i, i ∈ Y ↔ (i,2) ∈ C)
let value := fun (X Y : B) => 3 ^ (X ∩ Y).card
let possible :=
  ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D A I O : Finset (Fin n)) (p q : Fin k → Fin n),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ i, q i ∉ A ∧ q i ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
    ∀ X Y : B, ((Finset.univ.filter (fun C : Finset (Fin n) =>
      cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ i, i ∈ Y ↔ q i ∈ C))).card) % M =
      value X Y % M
let e := Nat.log2 M
let r := if M = 2 ^ e then (Finset.univ.filter (fun S : B => S.card < e)).card else 2 ^ k
(∀ X Y : B, (∀ C, physical C X Y → 4*k ≤ C.card) ∧
  (Finset.univ.filter (fun C : Finset V => physical C X Y ∧ C.card = 4*k)).card =
    value X Y) ∧ (possible ↔ r ≤ 2 ^ h) := by
  intro k h M hM
  constructor
  · intro X Y
    obtain ⟨lo, ct⟩ := @PEqualNP.Outside.L_lib_1585.physicalPart k X Y (fun _ => Classical.propDecidable _)
    refine ⟨lo, ?_⟩
    convert ct using 1
    apply congrArg (fun n : Nat => (3 : Nat) ^ n)
    apply congrArg (@Finset.card (Fin k))
    ext i
    simp only [Finset.mem_inter]
  · change PEqualNP.Outside.L_lib_1585.feasible k h M ↔ _
    rw [← PEqualNP.Outside.L_lib_1585.cardRetained]
    exact ⟨PEqualNP.Outside.L_lib_1585.lower k h M hM, PEqualNP.Outside.L_lib_1585.upper k h M hM⟩
