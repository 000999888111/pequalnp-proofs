import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_2763_aux

abbrev Arc (n : Nat) := Fin n × Fin n

noncomputable def Pairs (n : Nat) : Finset (Arc n) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ : Finset (Arc n)).filter (fun e => e.1 ≠ e.2)

theorem pairMem {n : Nat} {e : Arc n} : e ∈ Pairs n ↔ e.1 ≠ e.2 := by simp [Pairs]

theorem pairsSize (n : Nat) : (Pairs n).card + n = n*n := by
  classical
  have h : Finset.univ \ Pairs n = (Finset.univ : Finset (Fin n)).image (fun i => (i,i)) := by
    ext ⟨x,y⟩
    simp [pairMem, Prod.mk.injEq, eq_comm]
  have q := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Pairs n))
  rw [h, Finset.card_image_of_injective _ (fun x y eq => congrArg Prod.fst eq)] at q
  simpa [add_comm, Fintype.card_prod] using q

noncomputable def Cost {n : Nat} (E : Finset (Arc n)) (X : Finset (Fin n)) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  X.card + (Finset.univ.filter (fun i : Fin n =>
    i ∉ X ∨ ∃ j : Fin n, (i,j) ∈ E ∧ j ∉ X)).card

def Admits {n : Nat} (E : Finset (Arc n)) : Prop :=
  ∃ X : Fin (n+1) → Finset (Fin n),
    (∀ r, (X r).card = r.val ∧ Cost E (X r) = n) ∧ (∀ r s, r ≤ s → X r ⊆ X s)

noncomputable def Count {n : Nat} (A B : Finset (Arc n)) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (A.powerset.image (fun X => B.powerset.filter (fun Y => Admits (X ∪ Y)))).card

theorem closedCost {n : Nat} (E : Finset (Arc n)) (X : Finset (Fin n)) :
    Cost E X = n ↔ ∀ (i j : Fin n), (i,j) ∈ E → i ∈ X → j ∈ X := by
  classical
  unfold Cost
  let B := Finset.univ \ X
  let C := Finset.univ.filter (fun i : Fin n => i ∉ X ∨ ∃ j : Fin n, (i,j) ∈ E ∧ j ∉ X)
  have sub : B ⊆ C := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_sdiff.mp hi).2⟩
  have bc : B.card + X.card = n := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  have same (d : DecidablePred (fun i : Fin n => i ∉ X ∨ ∃ j : Fin n, (i,j) ∈ E ∧ j ∉ X)) :
      @Finset.filter _ _ d Finset.univ = C := by
    ext i
    simp [C]
  rw [same]
  constructor
  · intro h i j he hi
    by_contra hn
    have eq : B = C := Finset.eq_of_subset_of_card_le sub (by omega)
    have ci : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨j,he,hn⟩⟩
    exact (Finset.mem_sdiff.mp (eq.symm ▸ ci)).2 hi
  · intro h
    have eq : B = C := by
      apply Finset.Subset.antisymm sub
      intro i hi
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hi).2 with hn | ⟨j,he,hn⟩
      · exact hn
      · exact fun hi => hn (h _ _ he hi)
    rw [← eq]
    omega

theorem separates {n : Nat} (X : Fin (n+1) → Finset (Fin n))
    (xc : ∀ r, (X r).card = r.val) (xm : ∀ r s, r ≤ s → X r ⊆ X s)
    {a b : Fin n} (ne : a ≠ b) : ¬ ∀ r, a ∈ X r ↔ b ∈ X r := by
  classical
  intro eq
  have none : ∀ (k : Nat) (hk : k ≤ n), a ∉ X ⟨k,by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro h ha
      have h := Finset.card_pos.mpr ⟨a,ha⟩
      rw [xc] at h
      exact (Nat.lt_irrefl 0 h)
    | succ k ih =>
      intro hk ha
      let r : Fin (n+1) := ⟨k, by omega⟩
      let s : Fin (n+1) := ⟨k+1, by omega⟩
      have hn : a ∉ X r := ih (by omega)
      have hb : b ∈ X s := (eq s).mp ha
      have hn' : b ∉ X r := fun hv => hn ((eq r).mpr hv)
      have sub : ({a,b} : Finset (Fin n)) ⊆ X s \ X r :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hn⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hb,hn'⟩)⟩
      have le := Finset.card_le_card sub
      rw [Finset.card_sdiff_of_subset (xm r s (Nat.le_succ k)), xc, xc] at le
      simp [ne, r, s] at le
  have h := none n le_rfl
  have hh : X ⟨n, Nat.lt_succ_self _⟩ = Finset.univ := (X _).eq_univ_of_card (by simp [xc])
  rw [hh] at h
  exact h (Finset.mem_univ _)

theorem noCycle4 {n : Nat} (E : Finset (Arc n)) {a b c d : Fin n} (ne : a ≠ b)
    (ab : (a,b) ∈ E) (bc : (b,c) ∈ E) (cd : (c,d) ∈ E) (da : (d,a) ∈ E) :
    ¬ Admits E := by
  rintro ⟨X,h,xm⟩
  apply separates X (fun r => (h r).1) xm ne
  intro r
  have cl := (closedCost E (X r)).mp (h r).2
  exact ⟨cl _ _ ab, fun hb => cl _ _ da (cl _ _ cd (cl _ _ bc hb))⟩

theorem admitLevel {n : Nat} (E : Finset (Arc n)) (L : Fin n → Nat)
    (step : ∀ z ∈ E, L z.2 < L z.1) : Admits E := by
  classical
  let w (a : Fin n) := L a * n + a.val
  have wlt {a b : Fin n} (h : L a < L b) : w a < w b := by
    calc
      w a < (L a+1)*n := by
        have := a.isLt
        simp only [w, Nat.add_mul, Nat.one_mul]
        omega
      _ ≤ L b*n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
      _ ≤ w b := Nat.le_add_right _ _
  have wi : Function.Injective w := by
    intro a b eq
    rcases lt_trichotomy (L a) (L b) with h | h | h
    · exact (ne_of_lt (wlt h) eq).elim
    · apply Fin.ext
      change L a * n + a.val = L b * n + b.val at eq
      rw [h] at eq
      omega
    · exact (ne_of_lt (wlt h) eq.symm).elim
  let W := (Finset.univ : Finset (Fin n)).image w
  have wcard : W.card = n := by simp [W, Finset.card_image_of_injective _ wi]
  let enc (a : Fin n) : ↥W := ⟨w a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have bij : Function.Bijective enc := by
    refine ⟨fun _ _ h => wi (congrArg Subtype.val h), ?_⟩
    intro a
    obtain ⟨x, _, h⟩ := Finset.mem_image.mp a.property
    exact ⟨x, Subtype.ext h⟩
  let rank := (Equiv.ofBijective enc bij).trans (W.orderIsoOfFin wcard).symm.toEquiv
  have rlt {a b : Fin n} (h : L a < L b) : rank a < rank b :=
    (W.orderIsoOfFin wcard).symm.strictMono (show enc a < enc b from wlt h)
  let X (r : Fin (n+1)) := Finset.univ.filter (fun a : Fin n => (rank a).val < r.val)
  have xs (r : Fin (n+1)) (a : Fin n) : a ∈ X r ↔ (rank a).val < r.val := by simp [X]
  refine ⟨X, fun r => ⟨?_, ?_⟩, ?_⟩
  · let h (x : Nat) (hx : x ∈ Finset.range r.val) : x < n :=
      lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.le_of_lt_succ r.isLt)
    calc
      (X r).card = ((Finset.range r.val).attachFin h).card := by
        apply Finset.card_bijective rank rank.bijective
        intro i
        simp [xs, Finset.mem_attachFin]
      _ = r.val := by simp
  · apply (closedCost E (X r)).mpr
    intro i j he hi
    exact (xs _ _).mpr (lt_trans (rlt (step (i,j) he)) ((xs _ _).mp hi))
  · intro r s hs i hi
    exact (xs _ _).mpr (lt_of_lt_of_le ((xs _ _).mp hi) hs)

section Density

variable {n m : Nat}

abbrev Quad (n : Nat) := Fin 4 ↪ Fin n
abbrev Cell (m : Nat) := Fin m × Fin m
abbrev Grid (n m : Nat) := Fin 4 × Fin m ↪ Fin n

def AArc (v : Grid n m) (c : Cell m) : Arc n := (v (0,c.1), v (1,c.2))
def BArc (v : Grid n m) (c : Cell m) : Arc n := (v (2,c.2), v (3,c.1))

noncomputable def Kept (A B : Finset (Arc n)) (v : Grid n m) : Finset (Cell m) :=
  Finset.univ.filter (fun c => AArc v c ∈ A ∧ BArc v c ∈ B)

theorem keptMem {A B : Finset (Arc n)} {v : Grid n m} {c : Cell m} :
    c ∈ Kept A B v ↔ AArc v c ∈ A ∧ BArc v c ∈ B := by simp [Kept]

def Apart (e f : Arc n) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

noncomputable def Eligible (B : Finset (Arc n)) (e : Arc n) : Finset (Arc n) := by
  classical
  exact B.filter (Apart e)

theorem eligibleBound (B : Finset (Arc n)) (e : Arc n) :
    B.card ≤ (Eligible B e).card + 4*n := by
  classical
  let Bad := B.filter (fun f => ¬ Apart e f)
  let Cut (i : Fin n) (b : Bool) := B.filter (fun f => (if b then f.1 else f.2) = i)
  have sizeCut (i : Fin n) (b : Bool) : (Cut i b).card ≤ n := by
    calc
      _ ≤ (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_le_card_of_injOn (fun f : Arc n => if b then f.2 else f.1)
          (fun _ _ => Finset.mem_univ _)
        intro a ha f hf eq
        have a₀ := (Finset.mem_filter.mp ha).2
        have f₀ := (Finset.mem_filter.mp hf).2
        cases b
        · exact Prod.ext (by simpa using eq) (a₀.trans f₀.symm)
        · exact Prod.ext (a₀.trans f₀.symm) (by simpa using eq)
      _ = n := by simp
  have stuck : Bad ⊆ Cut e.1 true ∪ Cut e.1 false ∪ Cut e.2 true ∪ Cut e.2 false := by
    intro f hf
    have a := (Finset.mem_filter.mp hf).1
    have b := (Finset.mem_filter.mp hf).2
    unfold Apart at b
    push Not at b
    simp [Cut, a, eq_comm] at b ⊢
    tauto
  have h := Finset.card_le_card stuck
  have c₁ := Finset.card_union_le (Cut e.1 true ∪ Cut e.1 false ∪ Cut e.2 true) (Cut e.2 false)
  have c₂ := Finset.card_union_le (Cut e.1 true ∪ Cut e.1 false) (Cut e.2 true)
  have c₃ := Finset.card_union_le (Cut e.1 true) (Cut e.1 false)
  have g : B \ Bad = Eligible B e := by
    ext f
    simp [Bad, Eligible]
    tauto
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun f => ¬ Apart e f) B)
  change (B \ Bad).card + Bad.card = B.card at hsum
  rw [g] at hsum
  have s₁ := sizeCut e.1 true
  have s₂ := sizeCut e.1 false
  have s₃ := sizeCut e.2 true
  have s₄ := sizeCut e.2 false
  omega

noncomputable def GoodPairs (A B : Finset (Arc n)) : Finset (Arc n × Arc n) := by
  classical
  exact (A.product B).filter (fun z => Apart z.1 z.2)

theorem goodPairsSize (A B : Finset (Arc n)) :
    (GoodPairs A B).card = ∑ e ∈ A, (Eligible B e).card := by
  classical
  simp only [GoodPairs, Eligible, Finset.card_filter]
  exact Finset.sum_product' A B (fun e f => if Apart e f then (1 : Nat) else 0)

def QuadArcs (q : Quad n) : Arc n × Arc n := ((q 0, q 1),(q 2, q 3))

noncomputable def Good (A B : Finset (Arc n)) : Finset (Quad n) :=
  Finset.univ.filter (fun q => (QuadArcs q).1 ∈ A ∧ (QuadArcs q).2 ∈ B)

set_option maxHeartbeats 600000 in
theorem goodEnough (A B : Finset (Arc n)) (a : A ⊆ Pairs n) (b : B ⊆ Pairs n) :
    (GoodPairs A B).card ≤ (Good A B).card := by
  classical
  apply Finset.card_le_card_of_surjOn QuadArcs
  rintro ⟨e,f⟩ hx
  obtain ⟨h,hab⟩ := Finset.mem_filter.mp hx
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
  have ea := pairMem.mp (a ha)
  have fb := pairMem.mp (b hb)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hab
  let g : Fin 4 → Fin n := ![e.1,e.2,f.1,f.2]
  have inj : Function.Injective g := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp [g] at h
    all_goals first
      | exact (ea h).elim
      | exact (ea h.symm).elim
      | exact (fb h).elim
      | exact (fb h.symm).elim
      | exact (h₁ h).elim
      | exact (h₁ h.symm).elim
      | exact (h₂ h).elim
      | exact (h₂ h.symm).elim
      | exact (h₃ h).elim
      | exact (h₃ h.symm).elim
      | exact (h₄ h).elim
      | exact (h₄ h.symm).elim
  let q : Quad n := ⟨g,inj⟩
  have eq : QuadArcs q = (e,f) := by simp [QuadArcs, q, g]
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [eq]; exact ⟨ha,hb⟩⟩, eq⟩

theorem countGood (A B : Finset (Arc n)) (hn : 64 ≤ n)
    (a : A ⊆ Pairs n) (b : B ⊆ Pairs n)
    (ha : (Pairs n).card ≤ 3*A.card) (hb : (Pairs n).card ≤ 3*B.card) :
    (n*n)*(n*n) ≤ 16*(Good A B).card := by
  classical
  have ps := pairsSize n
  have bn : 52*n ≤ n*n := Nat.mul_le_mul_right _ (by omega)
  have a4 : n*n ≤ 4*A.card := by omega
  have b4 (e : Arc n) : n*n ≤ 4*(Eligible B e).card := by
    have h := eligibleBound B e
    omega
  have hmul : (n*n)*A.card ≤ 4*(GoodPairs A B).card := by
    calc
      _ = ∑ _ ∈ A, n*n := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ A, 4*(Eligible B e).card := Finset.sum_le_sum (fun e _ => b4 e)
      _ = _ := by rw [← Finset.mul_sum, goodPairsSize]
  calc
    _ ≤ (4*A.card)*(n*n) := Nat.mul_le_mul_right _ a4
    _ = 4*((n*n)*A.card) := by ring
    _ ≤ 4*(4*(GoodPairs A B).card) := Nat.mul_le_mul_left _ hmul
    _ = 16*(GoodPairs A B).card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (goodEnough A B a b)

def Eval (q : Quad n) (p : Equiv.Perm (Fin n)) : Quad n := q.trans p.toEmbedding

theorem evalPoint (q r s : Quad n) :
    (Finset.univ.filter (fun p => Eval q p = r)).card =
      (Finset.univ.filter (fun p => Eval q p = s)).card := by
  classical
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair r s r.injective s.injective
  let F : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨fun p => p.trans σ, fun p => p.trans σ.symm, by intro p; ext i; simp,
      by intro p; ext i; simp⟩
  apply Finset.card_bijective F F.bijective
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    apply Function.Embedding.ext
    intro i
    have hh := congrArg (fun z : Quad n => z i) h
    change p (q i) = r i at hh
    change σ (p (q i)) = s i
    rw [hh, hs]
  · intro h
    apply Function.Embedding.ext
    intro i
    have hh := congrArg (fun z : Quad n => z i) h
    change σ (p (q i)) = s i at hh
    exact σ.injective (hh.trans (hs i).symm)

theorem hitAverage (q : Quad n) (G : Finset (Quad n)) :
    (Finset.univ.filter (fun p => Eval q p ∈ G)).card * Fintype.card (Quad n) =
      Fintype.card (Equiv.Perm (Fin n))*G.card := by
  classical
  let r := (Finset.univ.filter (fun p => Eval q p = q)).card
  have row (s : Quad n) : (Finset.univ.filter (fun p => Eval q p = s)).card = r :=
    evalPoint q s q
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := Eval q) (fun _ _ => Finset.mem_univ _)
  have h' := Finset.sum_card_fiberwise_eq_card_filter Finset.univ G (Eval q)
  simp_rw [row] at h h'
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h h'
  rw [← h',h]
  simp [mul_comm, mul_left_comm]

def CellQuad (v : Grid n m) (c : Cell m) : Quad n :=
  ⟨fun k => v (k, if k = 0 ∨ k = 3 then c.1 else c.2),
    fun _ _ he => congrArg Prod.fst (v.injective he)⟩

theorem cellHit (A B : Finset (Arc n)) (v : Grid n m) (c : Cell m) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => c ∈ Kept A B (v.trans p.toEmbedding))).card *
      Fintype.card (Quad n) = Fintype.card (Equiv.Perm (Fin n))*(Good A B).card := by
  have eq : Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      c ∈ Kept A B (v.trans p.toEmbedding)) = Finset.univ.filter (fun p => Eval (CellQuad v c) p ∈ Good A B) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, keptMem, Good]
    rfl
  rw [eq]
  exact hitAverage _ _

theorem gridAverage (A B : Finset (Arc n)) (v : Grid n m) :
    (∑ p : Equiv.Perm (Fin n), (Kept A B (v.trans p.toEmbedding)).card) * Fintype.card (Quad n) =
      m*m*Fintype.card (Equiv.Perm (Fin n))*(Good A B).card := by
  classical
  let count (p : Equiv.Perm (Fin n)) (c : Cell m) : Nat :=
    if c ∈ Kept A B (v.trans p.toEmbedding) then 1 else 0
  have inner (p : Equiv.Perm (Fin n)) :
      (Kept A B (v.trans p.toEmbedding)).card = ∑ c, count p c := by
    calc
      _ = (Finset.univ.filter (fun c => c ∈ Kept A B (v.trans p.toEmbedding))).card := by simp
      _ = _ := by simp only [Finset.card_filter, count]
  have outer (c : Cell m) : (∑ p, count p c) * Fintype.card (Quad n) =
      Fintype.card (Equiv.Perm (Fin n))*(Good A B).card := by
    have h := cellHit A B v c
    simpa only [count, Finset.card_filter] using h
  simp only [inner, Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := (Finset.univ : Finset (Cell m)))]
  rw [Finset.sum_mul]
  simp [outer, Fintype.card_prod, mul_assoc]

set_option maxHeartbeats 600000 in
theorem denseGrid (A B : Finset (Arc n)) (hn : 64 ≤ n)
    (a : A ⊆ Pairs n) (b : B ⊆ Pairs n)
    (ha : (Pairs n).card ≤ 3*A.card) (hb : (Pairs n).card ≤ 3*B.card) :
    ∃ v : Grid n (n/4), n*n ≤ 512*(Kept A B v).card := by
  classical
  let m := n/4
  have hm : 4*m ≤ n := by dsimp [m]; omega
  have hnm : n ≤ 5*m := by dsimp [m]; omega
  let base : Grid n m := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hm)
  let size (p : Equiv.Perm (Fin n)) := (Kept A B (base.trans p.toEmbedding)).card
  obtain ⟨p, _, pmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Equiv.Perm (Fin n))) size ⟨Equiv.refl _, Finset.mem_univ _⟩
  refine ⟨base.trans p.toEmbedding, ?_⟩
  change n*n ≤ 512*size p
  let T := Fintype.card (Equiv.Perm (Fin n))
  let Q := Fintype.card (Quad n)
  let G := (Good A B).card
  have tp : 0 < T := Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  have qq : Q ≤ (n*n)*(n*n) := by
    have ub := Fintype.card_le_of_injective (fun q : Quad n => (q : Fin 4 → Fin n))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    simp only [Fintype.card_fun, Fintype.card_fin] at ub
    exact ub.trans_eq (by ring)
  have hh : ∑ q, size q ≤ T*size p := by
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin n), size p := Finset.sum_le_sum (fun q hq => pmax q hq)
      _ = _ := by simp [T]
  have rav : m*m*T*G = (∑ q, size q)*Q := (gridAverage A B base).symm
  have pick : m*m*G ≤ size p*Q := by
    apply Nat.le_of_mul_le_mul_left (c := T) _ tp
    calc
      _ = m*m*T*G := by ring
      _ = _ := rav
      _ ≤ (T*size p)*Q := Nat.mul_le_mul_right _ hh
      _ = _ := by ring
  have nn : n*n ≤ 25*(m*m) := calc
    _ ≤ (5*m)*(5*m) := Nat.mul_le_mul hnm hnm
    _ = _ := by ring
  have bound : (n*n)*((n*n)*(n*n)) ≤ (400*size p)*((n*n)*(n*n)) := calc
    _ ≤ (25*(m*m))*(16*G) := Nat.mul_le_mul nn (countGood A B hn a b ha hb)
    _ = 400*(m*m*G) := by ring
    _ ≤ 400*(size p*Q) := Nat.mul_le_mul_left _ pick
    _ ≤ 400*(size p*((n*n)*(n*n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ qq)
    _ = _ := by ring
  have np : 0 < n := by omega
  have hk := Nat.le_of_mul_le_mul_right bound (Nat.mul_pos (Nat.mul_pos np np) (Nat.mul_pos np np))
  omega

end Density

section Query

variable {n m : Nat}

def YZ (v : Grid n m) (j : Fin m) : Arc n := (v (1,j),v (2,j))
def TX (v : Grid n m) (i : Fin m) : Arc n := (v (3,i),v (0,i))

noncomputable def Fixed (v : Grid n m) : Finset (Arc n) :=
  Finset.univ.image (YZ v) ∪ Finset.univ.image (TX v)

theorem yzFixed (v : Grid n m) (j : Fin m) : YZ v j ∈ Fixed v :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem txFixed (v : Grid n m) (i : Fin m) : TX v i ∈ Fixed v :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem differentTag (v : Grid n m) {a b : Fin 4} (h : a ≠ b) (i j : Fin m) :
    v (a,i) ≠ v (b,j) :=
  fun eq => h (congrArg Prod.fst (v.injective eq))

theorem fixedPairs (v : Grid n m) : Fixed v ⊆ Pairs n := by
  intro e he
  apply pairMem.mpr
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact differentTag v (by decide : (1 : Fin 4) ≠ 2) j j
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact differentTag v (by decide : (3 : Fin 4) ≠ 0) i i

noncomputable def Test (v : Grid n m) (S : Finset (Cell m)) (c : Cell m) : Finset (Arc n) :=
  Fixed v ∪ (S.image (AArc v) ∪ {BArc v c})

noncomputable def liftLevel (v : Grid n m) (f : Fin 4 × Fin m → Nat) (a : Fin n) : Nat := by
  classical
  exact if h : ∃ t, v t = a then f (Classical.choose h) else 0

theorem liftAt (v : Grid n m) (f : Fin 4 × Fin m → Nat) (t : Fin 4 × Fin m) :
    liftLevel v f (v t) = f t := by
  classical
  have h : ∃ u, v u = v t := ⟨t, rfl⟩
  rw [liftLevel, dite_eq_left h, v.injective (Classical.choose_spec h)]

set_option maxHeartbeats 600000 in
theorem exactTest (v : Grid n m) (S : Finset (Cell m)) (c : Cell m) :
    Admits (Test v S c) ↔ c ∉ S := by
  classical
  constructor
  · intro h hit
    have a : AArc v c ∈ Test v S c :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image_of_mem _ hit))))
    have b : BArc v c ∈ Test v S c :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))))
    have y : YZ v c.2 ∈ Test v S c := Finset.mem_union.mpr (Or.inl (yzFixed v _))
    have t : TX v c.1 ∈ Test v S c := Finset.mem_union.mpr (Or.inl (txFixed v _))
    exact noCycle4 _ (differentTag v (by decide : (0 : Fin 4) ≠ 1) _ _) a y b t h
  · intro miss
    let f (z : Fin 4 × Fin m) : Nat :=
      if z.1 = 0 then (if z.2 = c.1 then 2 else 6)
      else if z.1 = 1 then (if z.2 = c.2 then 5 else 1)
      else if z.1 = 2 then (if z.2 = c.2 then 4 else 0)
      else (if z.2 = c.1 then 3 else 7)
    let L := liftLevel v f
    have x (i : Fin m) : L (v (0,i)) = if i = c.1 then 2 else 6 := by simp [L, liftAt, f]
    have y (j : Fin m) : L (v (1,j)) = if j = c.2 then 5 else 1 := by simp [L, liftAt, f]
    have z (j : Fin m) : L (v (2,j)) = if j = c.2 then 4 else 0 := by simp [L, liftAt, f]
    have t (i : Fin m) : L (v (3,i)) = if i = c.1 then 3 else 7 := by simp [L, liftAt, f]
    apply admitLevel _ L
    intro e he
    rcases Finset.mem_union.mp he with hf | hv
    · rcases Finset.mem_union.mp hf with h | h
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
        change L (v (2,j)) < L (v (1,j))
        rw [z,y]
        split <;> simp_all
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        change L (v (0,i)) < L (v (3,i))
        rw [x,t]
        split <;> simp_all
    · rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
        change L (v (1,q.2)) < L (v (0,q.1))
        rw [y,x]
        by_cases hi : q.1 = c.1 <;> by_cases hj : q.2 = c.2
        · exact (miss (Prod.ext hi hj ▸ hq)).elim
        all_goals simp [hi,hj]
      · obtain rfl := Finset.mem_singleton.mp h
        change L (v (3,c.1)) < L (v (2,c.2))
        simp [t,z]

noncomputable def Encode (A : Finset (Arc n)) (v : Grid n m) (S : Finset (Cell m)) :
    Finset (Arc n) := (Fixed v ∩ A) ∪ S.image (AArc v)

noncomputable def Probe (B : Finset (Arc n)) (v : Grid n m) (c : Cell m) :
    Finset (Arc n) := (Fixed v ∩ B) ∪ {BArc v c}

theorem combineTest (A B : Finset (Arc n)) (v : Grid n m) (h : Fixed v ⊆ A ∪ B)
    (S : Finset (Cell m)) (c : Cell m) : Encode A v S ∪ Probe B v c = Test v S c := by
  classical
  ext e
  have h' (he : e ∈ Fixed v) : e ∈ A ∨ e ∈ B := Finset.mem_union.mp (h he)
  simp only [Encode, Probe, Test, Finset.mem_union, Finset.mem_inter]
  tauto

noncomputable def Answers (B X : Finset (Arc n)) : Finset (Finset (Arc n)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  B.powerset.filter (fun Y => Admits (X ∪ Y))

theorem countLower (A B : Finset (Arc n)) (v : Grid n m)
    (h : ∀ e ∈ Fixed v, e ∈ A ∨ e ∈ B) :
    2^(Kept A B v).card ≤ Count A B := by
  classical
  have hsub : Fixed v ⊆ A ∪ B := fun _ he => Finset.mem_union.mpr (h _ he)
  let K := Kept A B v
  rw [← Finset.card_powerset]
  have countEq : Count A B = (A.powerset.image (Answers B)).card := by
    unfold Count
    apply congrArg Finset.card
    ext R
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨X,hX,hx⟩
      refine ⟨X,hX,?_⟩
      rw [← hx]
      ext Y
      simp [Answers]
    · rintro ⟨X,hX,hx⟩
      refine ⟨X,hX,?_⟩
      rw [← hx]
      ext Y
      simp [Answers]
  rw [countEq]
  apply Finset.card_le_card_of_injOn (fun X => Answers B (Encode A v X))
  · intro X hX
    apply Finset.mem_image_of_mem
    apply Finset.mem_powerset.mpr
    intro e he
    rcases Finset.mem_union.mp he with hf | hf
    · exact (Finset.mem_inter.mp hf).2
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hf
      exact (keptMem.mp (Finset.mem_powerset.mp hX hc)).1
  · intro X hX Y hY eq
    ext c
    by_cases hc : c ∈ K
    · have hp : Probe B v c ⊆ B := by
        intro e he
        rcases Finset.mem_union.mp he with hl | hr
        · exact (Finset.mem_inter.mp hl).2
        · obtain rfl := Finset.mem_singleton.mp hr
          exact (keptMem.mp hc).2
      have answer (S : Finset (Cell m)) :
          Probe B v c ∈ Answers B (Encode A v S) ↔ c ∉ S := by
        simp only [Answers, Finset.mem_filter, Finset.mem_powerset, hp, true_and]
        have he (d : DecidableEq (Arc n)) :
            (letI : DecidableEq (Arc n) := d;
              Encode A v S ∪ Probe B v c) = Test v S c := by
          have hd : d = (fun a b : Arc n => instDecidableEqProd a b) := Subsingleton.elim _ _
          rw [hd]
          exact combineTest A B v hsub S c
        rw [he (fun a b => Classical.propDecidable (a = b))]
        exact exactTest v S c
      have same := Finset.ext_iff.mp eq (Probe B v c)
      rw [answer,answer] at same
      exact not_iff_not.mp same
    · have x : c ∉ X := fun he => hc (Finset.mem_powerset.mp hX he)
      have y : c ∉ Y := fun he => hc (Finset.mem_powerset.mp hY he)
      simp [x,y]

def rot : Equiv.Perm (Fin 4) where
  toFun i := i+2
  invFun i := i+2
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

def Turn (v : Grid n m) : Grid n m :=
  (rot.prodCongr (Equiv.refl (Fin m))).toEmbedding.trans v

theorem turnSize (A B : Finset (Arc n)) (v : Grid n m) :
    (Kept A B v).card = (Kept B A (Turn v)).card := by
  apply Finset.card_bijective (Equiv.prodComm (Fin m) (Fin m)) (Equiv.prodComm _ _).bijective
  intro c
  simp only [keptMem]
  exact and_comm

theorem counts (n : Nat) [DecidableEq (Arc n)] (hn : 64 ≤ n) (A : Finset (Arc n)) (a : A ⊆ Pairs n)
    (ha : (Pairs n).card ≤ 3*A.card) (hb : (Pairs n).card ≤ 3*(Pairs n \ A).card) :
    ∃ d : Nat, n*n ≤ 512*d ∧ 2^d ≤ Count A (Pairs n \ A) ∧ 2^d ≤ Count (Pairs n \ A) A := by
  classical
  let B := Pairs n \ A
  have b : B ⊆ Pairs n := Finset.sdiff_subset
  obtain ⟨v,hv⟩ := denseGrid A B hn a b ha hb
  have cover (w : Grid n (n/4)) : ∀ e ∈ Fixed w, e ∈ A ∨ e ∈ B := by
    intro e he
    by_cases ho : e ∈ A
    · exact Or.inl ho
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨fixedPairs w he, ho⟩)
  refine ⟨(Kept A B v).card,hv,countLower A B v (cover v),?_⟩
  rw [turnSize A B v]
  exact countLower B A (Turn v) (fun e he => (cover _ e he).symm)

end Query

end PEqualNP.Outside.L_lib_2763_aux

open PEqualNP.Outside.L_lib_2763_aux in
theorem PEqualNP.Outside.L_lib_2763 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : ℕ, 64 ≤ n →
  let V := Fin n
  let pairs := (Finset.univ : Finset (V × V)).filter (fun e => e.1 ≠ e.2)
  let admits := fun E : Finset (V × V) =>
    let cost := fun X : Finset V => X.card +
      (Finset.univ.filter (fun i : V => i ∉ X ∨ ∃ j : V, (i,j) ∈ E ∧ j ∉ X)).card
    ∃ X : Fin (n+1) → Finset V,
      (∀ r, (X r).card = r.val ∧ cost (X r) = n) ∧ (∀ r s, r ≤ s → X r ⊆ X s)
  let count := fun A B : Finset (V × V) =>
    (A.powerset.image (fun X => B.powerset.filter (fun Y => admits (X ∪ Y)))).card
  ∀ A : Finset (V × V), A ⊆ pairs →
    let B := pairs \ A
    pairs.card ≤ 3*A.card → pairs.card ≤ 3*B.card →
    ∃ d : ℕ, n*n ≤ 512*d ∧ 2^d ≤ count A B ∧ 2^d ≤ count B A := by
  dsimp only
  intro n hn A ha hl hr
  exact @counts n (fun a b => Classical.propDecidable (a = b)) hn A ha hl hr
