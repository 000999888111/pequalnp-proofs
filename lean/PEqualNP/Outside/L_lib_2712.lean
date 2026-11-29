import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2712_aux

abbrev Bits (k : ℕ) := Finset (Fin k)
abbrev Edges (k r : ℕ) := Finset (Fin k × (Fin k ⊕ Fin r))

def legal {k r : ℕ} (E : Edges k r) (X A : Bits k) (B : Bits r) :=
  ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun j => j ∈ B)

def reports {k r : ℕ} (E : Edges k r) (p : Fin k → ℕ) (q : Fin r → ℕ)
    (c : ℕ) (h : Bits k → ℕ) :=
  ∀ X, (∃ A B, legal E X A B ∧ A.sum p + B.sum q + h X = c) ∧
    ∀ A B, legal E X A B → c ≤ A.sum p + B.sum q + h X

def paired {k r : ℕ} (E : Edges k r) (i a : Fin k) :=
  (a,Sum.inl i) ∈ E ∧ ∀ j, (a,Sum.inl j) ∈ E → j=i

theorem mateExist {k r : ℕ} {E : Edges k r} {p : Fin k → ℕ} {q : Fin r → ℕ}
    {c : ℕ} {h : Bits k → ℕ} (spec : reports E p q c h)
    (hz : h ∅ = 0) (pos : ∀ i, 0 < h {i}) (i : Fin k) :
    ∃ a, paired E i a := by
  classical
  obtain ⟨A,B,ok,cost⟩ := (spec {i}).1
  by_contra no
  have emp : legal E ∅ A B := by
    rintro ⟨a,(j|j)⟩ he
    · by_cases ha : a ∈ A
      · exact Or.inl ha
      · have ji : j = i := by
          simpa using (ok (a,Sum.inl j) he).resolve_left ha
        subst j
        exact (no ⟨a,he,fun j hj => by
          simpa using (ok (a,Sum.inl j) hj).resolve_left ha⟩).elim
    · exact ok (a,Sum.inr j) he
  have low := (spec ∅).2 A B emp
  rw [hz,add_zero] at low
  have pp := pos i
  omega

theorem mates {k r : ℕ} {E : Edges k r} {p : Fin k → ℕ} {q : Fin r → ℕ}
    {c : ℕ} {h : Bits k → ℕ} (spec : reports E p q c h)
    (hz : h ∅ = 0) (pos : ∀ i, 0 < h {i}) :
    ∃ e : Equiv.Perm (Fin k), ∀ i, paired E i (e i) := by
  classical
  choose m hm using mateExist spec hz pos
  have inj : Function.Injective m := by
    intro i j e
    have jE : (m i,Sum.inl j) ∈ E := by rw [e]; exact (hm j).1
    exact ((hm i).2 j jE).symm
  let e := Equiv.ofBijective m ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  exact ⟨e,hm⟩

section Form
variable {k r : ℕ} (E : Edges k r) (p : Fin k → ℕ) (q : Fin r → ℕ)
variable (e : Equiv.Perm (Fin k))

def nbr (b : Fin r) : Bits k := Finset.univ.filter (fun i => (e i,Sum.inr b) ∈ E)

def hidden (S : Bits k) : Bits r := Finset.univ.filter (fun b => (nbr E e b ∩ S).Nonempty)

theorem memHidden {b : Fin r} {S : Bits k} :
    b ∈ hidden E e S ↔ (nbr E e b ∩ S).Nonempty :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

def omits (A : Bits k) : Bits k := Finset.univ.filter (fun i => e i ∉ A)

def purchased (S : Bits k) : Bits k := Finset.univ.filter (fun a => e.symm a ∉ S)

theorem omitsPurchased (S : Bits k) : omits e (purchased e S) = S := by
  ext i
  simp [omits,purchased]

theorem sumLeftSplit (A : Bits k) :
    A.sum p + (omits e A).sum (fun i => p (e i)) = Finset.univ.sum p := by
  let C : Bits k := Finset.univ.filter (fun a => a ∉ A)
  have im : (omits e A).image e = C := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ (Finset.mem_filter.mp hi).2⟩
    · intro h
      refine Finset.mem_image.mpr ⟨e.symm a,?_ ,e.apply_symm_apply a⟩
      simpa [omits] using (Finset.mem_filter.mp h).2
  rw [← Finset.sum_image (fun _ _ _ _ h => e.injective h),im]
  have eq := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (fun a => a ∈ A) p
  simpa [C] using eq

theorem admissible {S X : Bits k} (pair : ∀ i, paired E i (e i)) (sub : S ⊆ X) :
    legal E X (purchased e S) (hidden E e S) := by
  rintro ⟨a,(i|b)⟩ he
  · by_cases aS : e.symm a ∈ S
    · right
      have h := (pair (e.symm a)).2 i (by simpa using he)
      exact h.symm ▸ sub aS
    · exact Or.inl (by simp [purchased,aS])
  · by_cases aS : e.symm a ∈ S
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨e.symm a,
        Finset.mem_inter.mpr ⟨by simpa [nbr] using he,aS⟩⟩⟩
    · exact Or.inl (by simp [purchased,aS])

theorem required {X A : Bits k} {B : Bits r}
    (pair : ∀ i, paired E i (e i)) (ok : legal E X A B) :
    omits e A ⊆ X ∧ hidden E e (omits e A) ⊆ B := by
  constructor
  · intro i hi
    exact (ok (e i,Sum.inl i) (pair i).1).resolve_left ((Finset.mem_filter.mp hi).2)
  · intro b hb
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    exact (ok (e i,Sum.inr b) (Finset.mem_filter.mp hi).2).resolve_left ((Finset.mem_filter.mp hj).2)

def raw (S : Bits k) : ℤ :=
  ((S.sum (fun i => p (e i)) : ℕ) : ℤ) - (((hidden E e S).sum q : ℕ) : ℤ)

theorem rawEmpty : raw E p q e ∅ = 0 := by
  simp [raw,hidden]

theorem rawTake {S : Bits k} {i : Fin k} (hi : i ∉ S) :
    raw E p q e S + raw E p q e {i} ≤ raw E p q e (insert i S) := by
  have hs : hidden E e (insert i S) = hidden E e S ∪ hidden E e {i} := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_union,memHidden]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨nv,hv⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Or.inr ⟨v,by simp [nv]⟩
      · exact Or.inl ⟨v,Finset.mem_inter.mpr ⟨nv,hv⟩⟩
    · rintro (⟨v,hv⟩|⟨v,hv⟩) <;> refine ⟨v,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,?_⟩⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hv).2
      · simpa only [Finset.mem_singleton.mp (Finset.mem_inter.mp hv).2] using Finset.mem_insert_self i S
  have idn := Finset.sum_union_inter (s₁:=hidden E e S) (s₂:=hidden E e {i}) (f:=q)
  have h : (hidden E e (insert i S)).sum q ≤ (hidden E e S).sum q + (hidden E e {i}).sum q := by
    rw [hs]
    exact Nat.le.intro idn
  unfold raw
  rw [Finset.sum_insert hi, Finset.sum_singleton]
  have hq : ((((hidden E e (insert i S)).sum q : ℕ) : ℤ)) ≤
      (((hidden E e S).sum q : ℕ) : ℤ) + (((hidden E e {i}).sum q : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at hq ⊢
  omega

theorem rawMono (single : ∀ i, 0 ≤ raw E p q e {i}) {S X : Bits k} (sub : S ⊆ X) :
    raw E p q e S ≤ raw E p q e X := by
  classical
  have exchange : ∀ D : Bits k, D ∪ S ⊆ X → raw E p q e S ≤ raw E p q e (D ∪ S) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | @insert i D hi ih =>
      intro ds
      have ds' : D ∪ S ⊆ X := (Finset.union_subset_union (Finset.subset_insert _ _) (fun _ h => h)).trans ds
      have hd := ih ds'
      rw [Finset.insert_union]
      by_cases existsAlready : i ∈ D ∪ S
      · simpa [Finset.insert_eq_of_mem existsAlready] using hd
      · have h := rawTake E p q e existsAlready
        have nonneg := single i
        omega
  have h := exchange (X \ S) (by simp [Finset.sdiff_union_of_subset sub])
  simpa [Finset.sdiff_union_of_subset sub] using h

theorem reportedRaw {c : ℕ} {h : Bits k → ℕ} (spec : reports E p q c h)
    (hz : h ∅ = 0) (pos : ∀ i, 0 < h {i}) (pair : ∀ i, paired E i (e i)) :
    ∀ X, (h X : ℤ) = raw E p q e X := by
  classical
  have baseline : c = Finset.univ.sum p := by
    obtain ⟨A,B,ok,budget⟩ := (spec ∅).1
    have os : omits e A = ∅ := Finset.subset_empty.mp (required E e pair ok).1
    have left := sumLeftSplit p e A
    rw [os,Finset.sum_empty,add_zero] at left
    rw [hz,add_zero,left] at budget
    have upper := (spec ∅).2 Finset.univ ∅ (fun _ _ => Or.inl (Finset.mem_univ _))
    simp only [hz,Finset.sum_empty,add_zero] at upper
    omega
  have low (X : Bits k) : raw E p q e X ≤ (h X : ℤ) := by
    have opt := (spec X).2 _ _ (admissible E e pair (show X ⊆ X from fun _ h => h))
    have split' := sumLeftSplit p e (purchased e X)
    rw [omitsPurchased] at split'
    rw [baseline] at opt
    unfold raw
    omega
  have up (X : Bits k) : ∃ S ⊆ X, (h X : ℤ) ≤ raw E p q e S := by
    obtain ⟨A,B,ok,budget⟩ := (spec X).1
    obtain ⟨sub,inc⟩ := required E e pair ok
    refine ⟨omits e A,sub,?_⟩
    have hs := Finset.sum_le_sum_of_subset (f:=q) inc
    change (hidden E e (omits e A)).sum q ≤ B.sum q at hs
    have split' := sumLeftSplit p e A
    rw [baseline] at budget
    unfold raw
    omega
  have single (i : Fin k) : 0 ≤ raw E p q e {i} := by
    obtain ⟨S,sub,le⟩ := up {i}
    have notEmpty : S.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, rawEmpty] at le
      have hi := pos i
      omega
    have eq : S = {i} := by
      obtain ⟨j,hj⟩ := notEmpty
      have ji := Finset.mem_singleton.mp (sub hj)
      subst j
      exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr hj)
    rw [eq] at le
    exact (Int.natCast_nonneg _).trans le
  intro X
  obtain ⟨S,sub,le⟩ := up X
  exact le_antisymm (le.trans (rawMono E p q e single sub)) (low X)

end Form

variable {α : Type*}

def truncDom (s : ℕ) (X : Finset α) := X.powerset.filter (fun A => A.card ≤ s)

def truncated (s : ℕ) (a : Finset α → ℤ) (X : Finset α) :=
  (truncDom s X).sum a

theorem truncAdd (s : ℕ) (a b : Finset α → ℤ) (X : Finset α) :
    truncated s (fun A => a A + b A) X = truncated s a X + truncated s b X :=
  Finset.sum_add_distrib

theorem truncSum {ι : Type*} (s : ℕ) (I : Finset ι) (q : ι → ℤ)
    (f : ι → Finset α → ℤ) (X : Finset α) :
    truncated s (fun A => ∑ i ∈ I, q i * f i A) X =
      ∑ i ∈ I, q i * truncated s (f i) X := by
  unfold truncated
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

variable [DecidableEq α]

theorem uniqueTrunc {s : ℕ} {a b : Finset α → ℤ}
    (agree : ∀ X : Finset α, X.card ≤ s → truncated s a X = truncated s b X) :
    ∀ X : Finset α, truncated s a X = truncated s b X := by
  have coeff : ∀ X : Finset α, X.card ≤ s → a X = b X := by
    intro X
    induction X using Finset.strongInductionOn with
    | _ X ih =>
      intro xs
      let D := truncDom s X
      have hx : X ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h),xs⟩
      have eq : D.sum a = D.sum b := agree X xs
      have eraseEq : (D.erase X).sum a = (D.erase X).sum b := by
        apply Finset.sum_congr rfl
        intro Y hy
        obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
        obtain ⟨sub,ys⟩ := Finset.mem_filter.mp hy
        exact ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp sub,ne⟩) ys
      rw [← Finset.sum_erase_add D a hx,← Finset.sum_erase_add D b hx,eraseEq] at eq
      exact add_left_cancel eq
  intro X
  exact Finset.sum_congr rfl (fun A h => coeff A (Finset.mem_filter.mp h).2)

def linCoef (a : α → ℤ) (A : Finset α) :=
  if A.card = 1 then A.sum a else 0

theorem linTrunc (s : ℕ) (hs : 1 ≤ s) (a : α → ℤ) (X : Finset α) :
    truncated s (linCoef a) X = X.sum a := by
  unfold truncated linCoef
  rw [← Finset.sum_filter]
  have im : X.image (fun i => ({i} : Finset α)) =
      (truncDom s X).filter (fun A => A.card = 1) := by
    apply Finset.ext
    intro A
    constructor
    · intro hi
      obtain ⟨i,hiX,hA⟩ := Finset.mem_image.mp hi
      subst A
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
        Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hiX), by simpa using hs⟩, by simp⟩
    · intro hi
      obtain ⟨hX,h1⟩ := Finset.mem_filter.mp hi
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
      exact Finset.mem_image.mpr ⟨i,Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
        (Finset.mem_singleton_self i),rfl⟩
  rw [← im,Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  simp only [Finset.sum_singleton]

def hinge (T X : Finset α) : ℤ := ((T ∩ X).card - 1 : ℕ)

def residue (s : ℕ) (T X : Finset α) : ℤ := ((T ∩ X).card - 1).choose s

def hingeCoef (T A : Finset α) : ℤ :=
  if A ⊆ T ∧ 2 ≤ A.card then (-1)^A.card else 0

def degrees (s : ℕ) := (Finset.range (s+1)).filter (fun d => 2 ≤ d)

theorem hingeDegree (s : ℕ) (T X : Finset α) :
    truncated s (hingeCoef T) X =
      ∑ d ∈ degrees s, (-1 : ℤ)^d * ((T ∩ X).card.choose d : ℤ) := by
  unfold truncated hingeCoef
  rw [← Finset.sum_filter]
  let U := (T ∩ X).powerset
  let D := degrees s
  have dom : (truncDom s X).filter (fun A => A ⊆ T ∧ 2 ≤ A.card) =
      U.filter (fun A => A.card ∈ D) := by
    apply Finset.ext
    intro A
    simp only [truncDom,U,D,degrees,Finset.mem_filter,Finset.mem_powerset,
      Finset.subset_inter_iff,Finset.mem_range]
    constructor
    · rintro ⟨⟨hx,hle⟩,ht,h2⟩
      exact ⟨⟨ht,hx⟩,Nat.lt_succ_of_le hle,h2⟩
    · rintro ⟨⟨ht,hx⟩,hlt,h2⟩
      exact ⟨⟨hx,Nat.le_of_lt_succ hlt⟩,ht,h2⟩
  rw [dom,← Finset.sum_fiberwise_of_maps_to (t:=D)
    (g:=fun A : Finset α => A.card) (fun _ h => (Finset.mem_filter.mp h).2)]
  apply Finset.sum_congr rfl
  intro d hd
  have fiber : (U.filter (fun A => A.card ∈ D)).filter (fun A => A.card = d) =
      (T ∩ X).powersetCard d := by
    apply Finset.ext
    intro A
    simp only [U,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,_⟩,eq⟩
      exact ⟨sub,eq⟩
    · rintro ⟨sub,eq⟩
      exact ⟨⟨sub,eq.symm ▸ hd⟩,eq⟩
  rw [fiber]
  calc
    _ = ∑ A ∈ (T ∩ X).powersetCard d, (-1 : ℤ)^d :=
      Finset.sum_congr rfl (fun _ h => by rw [(Finset.mem_powersetCard.mp h).2])
    _ = _ := by simp [Finset.card_powersetCard,mul_comm]

theorem binomialTail (s z : ℕ) (hs : 1 ≤ s) :
    (∑ d ∈ degrees s, (-1 : ℤ)^d * (z.choose d : ℤ)) =
      ((z-1 : ℕ) : ℤ) + (-1 : ℤ)^s * ((z-1).choose s : ℤ) := by
  cases z with
  | zero =>
    have c0 : Nat.choose 0 s = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [Nat.zero_sub,c0,Int.natCast_zero,mul_zero,add_zero]
    apply Finset.sum_eq_zero
    intro d hd
    have h2 := (Finset.mem_filter.mp hd).2
    have cd : Nat.choose 0 d = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [cd]
  | succ z =>
    let F (d : ℕ) := (-1 : ℤ)^d * ((z+1).choose d : ℤ)
    have low : (Finset.range (s+1)).filter (fun d => ¬2 ≤ d) = {0,1} := by
      apply Finset.ext
      intro d
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
      omega
    have split' := Finset.sum_filter_add_sum_filter_not
      (s:=Finset.range (s+1)) (fun d => 2 ≤ d) F
    change (degrees s).sum F + _ = _ at split'
    rw [low, Int.alternating_sum_range_choose_eq_choose] at split'
    have f01 : ({0,1} : Finset ℕ).sum F = -(z : ℤ) := by
      simp [F,Finset.sum_insert]
    rw [f01] at split'
    change (degrees s).sum F = (z : ℤ) + (-1 : ℤ)^s * (z.choose s : ℤ)
    linarith only [split']

theorem hingeTrunc (s : ℕ) (hs : 1 ≤ s) (T X : Finset α) :
    truncated s (hingeCoef T) X = hinge T X + (-1 : ℤ)^s * residue s T X := by
  rw [hingeDegree]
  exact binomialTail s (T ∩ X).card hs

theorem residueSmall (s : ℕ) (hs : 1 ≤ s) (T X : Finset α)
    (small : (T ∩ X).card ≤ s) : residue s T X = 0 := by
  have c := Nat.choose_eq_zero_of_lt (n:=(T ∩ X).card-1) (k:=s) (by omega)
  simp [residue,c]

def referenceAtom (T X : Finset α) : ℕ :=
  if T.card = 1 then (T ∩ X).card else (T ∩ X).card-1

def select (T : Finset α) (i : α) : ℤ := if i ∈ T then 1 else 0

theorem sumSelect (T X : Finset α) : X.sum (select T) = ((T ∩ X).card : ℤ) := by
  have eq : X.filter (fun i => i ∈ T) = T ∩ X := by
    apply Finset.ext
    intro i
    simp [and_comm]
  unfold select
  rw [← Finset.sum_filter,eq]
  simp

def referenceCoef (T A : Finset α) : ℤ :=
  if T.card = 1 then linCoef (select T) A else hingeCoef T A

theorem referenceTrunc (s : ℕ) (hs : 1 ≤ s) (T X : Finset α) (small : T.card ≤ s) :
    truncated s (referenceCoef T) X = (referenceAtom T X : ℤ) := by
  unfold referenceAtom referenceCoef
  split
  · rw [linTrunc s hs, sumSelect]
  · rw [hingeTrunc s hs,
      residueSmall s hs T X ((Finset.card_le_card Finset.inter_subset_left).trans small),
      mul_zero,add_zero]
    rfl

section Combine
variable {k r : ℕ} (E : Edges k r) (p : Fin k → ℕ) (q : Fin r → ℕ)
variable (e : Equiv.Perm (Fin k))

def nonemptyBit (Y : Bits k) : ℤ := if Y.Nonempty then 1 else 0

theorem hitSplit (T X : Bits k) :
    ((T ∩ X).card : ℤ) = nonemptyBit (T ∩ X) + hinge T X := by
  unfold nonemptyBit hinge
  split
  · rename_i h
    have := Finset.card_pos.mpr h
    omega
  · rename_i h
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

def net (i : Fin k) : ℤ :=
  (p (e i) : ℤ) - ∑ b : Fin r, (q b : ℤ) * select (nbr E e b) i

theorem rawAsHinges (X : Bits k) :
    raw E p q e X = X.sum (net E p q e) +
      ∑ b : Fin r, (q b : ℤ) * hinge (nbr E e b) X := by
  have hsum : (∑ b : Fin r, (q b : ℤ) * nonemptyBit (nbr E e b ∩ X)) =
      (((hidden E e X).sum q : ℕ) : ℤ) := by
    push_cast
    simp only [nonemptyBit,mul_ite,mul_one,mul_zero]
    rw [← Finset.sum_filter]
    rfl
  have csum : (∑ b : Fin r, (q b : ℤ) * ((nbr E e b ∩ X).card : ℤ)) =
      (((hidden E e X).sum q : ℕ) : ℤ) + ∑ b : Fin r, (q b : ℤ) * hinge (nbr E e b) X := by
    rw [← hsum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [hitSplit,mul_add]
  have rearrange : (∑ i ∈ X, ∑ b : Fin r, (q b : ℤ) * select (nbr E e b) i) =
      ∑ b : Fin r, (q b : ℤ) * ((nbr E e b ∩ X).card : ℤ) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,sumSelect]
  unfold raw net
  rw [Finset.sum_sub_distrib,rearrange,csum]
  push_cast
  ring

def hostCoef (A : Bits k) : ℤ :=
  linCoef (net E p q e) A + ∑ b : Fin r, (q b : ℤ) * hingeCoef (nbr E e b) A

def hostTail (s : ℕ) (X : Bits k) : ℤ :=
  ∑ b : Fin r, (q b : ℤ) * residue s (nbr E e b) X

theorem hostTrunc (s : ℕ) (hs : 1 ≤ s) (X : Bits k) :
    truncated s (hostCoef E p q e) X = raw E p q e X + (-1 : ℤ)^s * hostTail E q e s X := by
  unfold hostCoef hostTail
  rw [truncAdd,linTrunc s hs,truncSum,rawAsHinges]
  simp_rw [hingeTrunc s hs,mul_add]
  rw [Finset.sum_add_distrib, add_assoc]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

theorem hostTailSmall (s : ℕ) (hs : 1 ≤ s) (X : Bits k) (xs : X.card ≤ s) :
    hostTail E q e s X = 0 := by
  unfold hostTail
  apply Finset.sum_eq_zero
  intro b _
  rw [residueSmall s hs _ X ((Finset.card_le_card Finset.inter_subset_right).trans xs), mul_zero]

def grouped (T : Bits k) : ℕ := (Finset.univ.filter (fun b => nbr E e b = T)).sum q

def magnitude (s : ℕ) (u : Bits k → ℕ) (X : Bits k) : ℕ :=
  ∑ T ∈ (Finset.univ : Bits k).powerset, u T * ((T ∩ X).card - 1).choose s

theorem aggregateTail (s : ℕ) (X : Bits k) :
    hostTail E q e s X = (magnitude s (grouped E q e) X : ℤ) := by
  unfold hostTail magnitude
  push_cast
  rw [← Finset.sum_fiberwise_of_maps_to
    (t:=(Finset.univ : Bits k).powerset) (g:=nbr E e)
    (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
  apply Finset.sum_congr rfl
  intro T _
  unfold grouped
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [(Finset.mem_filter.mp hb).2]
  rfl

end Combine

def probes (k s : ℕ) : Finset (Bits k) :=
  (Finset.univ : Bits k).powerset.filter (fun T => 0 < T.card ∧ T.card ≤ s)

def reference {k : ℕ} (s : ℕ) (w : Bits k → ℕ) (X : Bits k) : ℕ :=
  ∑ T ∈ probes k s, w T * referenceAtom T X

def allRefCoef {k : ℕ} (s : ℕ) (w : Bits k → ℕ) (A : Bits k) : ℤ :=
  ∑ T ∈ probes k s, (w T : ℤ) * referenceCoef T A

theorem refTrunc {k : ℕ} (s : ℕ) (hs : 1 ≤ s) (w : Bits k → ℕ) (X : Bits k) :
    truncated s (allRefCoef s w) X = (reference s w X : ℤ) := by
  unfold allRefCoef reference
  push_cast
  rw [truncSum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [referenceTrunc s hs T X (Finset.mem_filter.mp hT).2.2]

theorem atomSingleton {k : ℕ} (T : Bits k) (i : Fin k) :
    referenceAtom T {i} = if T = {i} then 1 else 0 := by
  by_cases eq : T = {i}
  · subst T
    simp [referenceAtom]
  · simp only [ite_eq_right eq,referenceAtom]
    split
    · rename_i one
      obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
      have ji : j ≠ i := fun h => eq (by rw [h])
      have disj : Disjoint ({j} : Bits k) {i} := Finset.disjoint_singleton.mpr ji
      simp [Finset.disjoint_iff_inter_eq_empty.mp disj]
    · have h := Finset.card_le_card (Finset.inter_subset_right : T ∩ {i} ⊆ {i})
      simp only [Finset.card_singleton] at h
      omega

theorem refSingleton {k s : ℕ} (hs : 1 ≤ s) (w : Bits k → ℕ) (i : Fin k) :
    reference s w {i} = w {i} := by
  have inProbe : {i} ∈ probes k s := by simp [probes,hs]
  unfold reference
  rw [Finset.sum_eq_single_of_mem {i} inProbe]
  · simp [atomSingleton]
  · intro j _ ne
    simp [atomSingleton,ne]

theorem refEmpty {k : ℕ} (s : ℕ) (w : Bits k → ℕ) : reference s w ∅ = 0 := by
  simp [reference,referenceAtom]

theorem coverResidual {k r s : ℕ} (hs : 1 ≤ s) (w : Bits k → ℕ)
    (pos : ∀ i : Fin k, 0 < w {i}) (h : Bits k → ℕ)
    {E : Edges k r} {p : Fin k → ℕ} {q : Fin r → ℕ} {c : ℕ}
    (spec : reports E p q c h) (hz : h ∅ = 0)
    (agree : ∀ X : Bits k, X.card ≤ s → h X = reference s w X) :
    ∃ u : Bits k → ℕ, ∀ X : Bits k, if s % 2 = 1 then
      h X = reference s w X + magnitude s u X else
      reference s w X = h X + magnitude s u X := by
  have pos' (i : Fin k) : 0 < h {i} := by
    rw [agree {i} (by simpa using hs),refSingleton hs w i]
    exact pos i
  obtain ⟨e,pair⟩ := mates spec hz pos'
  have rh := reportedRaw E p q e spec hz pos' pair
  have same : ∀ X : Bits k, truncated s (hostCoef E p q e) X =
      truncated s (allRefCoef s w) X := by
    apply uniqueTrunc
    intro X xs
    rw [hostTrunc E p q e s hs,refTrunc s hs,hostTailSmall E q e s hs X xs,
      mul_zero,add_zero,← rh,agree X xs]
  refine ⟨grouped E q e,?_⟩
  intro X
  have step := same X
  rw [hostTrunc E p q e s hs,refTrunc s hs,← rh,aggregateTail] at step
  rw [neg_one_pow_eq_ite] at step
  by_cases side : s % 2 = 1
  · have odd : ¬ Even s := by
      rw [Nat.even_iff]
      omega
    rw [ite_eq_right odd] at step
    rw [ite_eq_left side]
    omega
  · have even : Even s := by
      rw [Nat.even_iff]
      omega
    rw [ite_eq_left even] at step
    rw [ite_eq_right side]
    omega

theorem determinantBound {n : ℕ} (a : Matrix (Fin n) (Fin n) ℤ) (k : ℕ)
    (hb : ∀ i j, |a i j| ≤ (k : ℤ)) :
    |a.det| ≤ (n.factorial : ℤ) * (k : ℤ)^n := by
  have permCount : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    simpa [Nat.card_eq_fintype_card] using (Nat.card_perm (α := Fin n))
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) * ∏ i, a (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin n), (k : ℤ)^n := by
      apply Finset.sum_le_sum
      intro σ _
      have signAbs : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rw [Int.abs_eq_natAbs,Int.units_natAbs]
        rfl
      rw [abs_mul,signAbs,one_mul,Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin n, (k : ℤ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hb (σ i) i)
        _ = _ := by simp
    _ = _ := by simp [permCount]

def square {R C : Type*} {n : ℕ} (a : R → C → ℤ)
    (rows : Fin n → R) (cols : Fin n → C) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => a (rows i) (cols j)

theorem squareRowsInject {R C : Type*} {n : ℕ} {a : R → C → ℤ}
    {rows : Fin n → R} {cols : Fin n → C} (nz : (square a rows cols).det ≠ 0) :
    Function.Injective rows := by
  intro i j h
  by_contra ne
  apply nz
  apply Matrix.det_zero_of_row_eq ne
  funext x
  exact congrArg (fun r => a r (cols x)) h

theorem squareColsInject {R C : Type*} {n : ℕ} {a : R → C → ℤ}
    {rows : Fin n → R} {cols : Fin n → C} (nz : (square a rows cols).det ≠ 0) :
    Function.Injective cols := by
  intro i j h
  by_contra ne
  apply nz
  apply Matrix.det_zero_of_column_eq ne
  intro x
  exact congrArg (a (rows x)) h

theorem boundedNull {R C : Type*} [Fintype R] [Fintype C]
    (m k : ℕ) (hk : 1 ≤ k) (rc : Fintype.card R ≤ m) (cc : m < Fintype.card C)
    (a : R → C → ℤ) (ha : ∀ r c, |a r c| ≤ (k : ℤ)) :
    ∃ v : C → ℤ, (∃ c, v c ≠ 0) ∧ (∀ c, |v c| ≤ ((m.factorial * k^m : ℕ) : ℤ)) ∧
      ∀ r, ∑ c, a r c * v c = 0 := by
  classical
  let P (d : ℕ) := ∃ (rs : Fin d → R) (cs : Fin d → C), (square a rs cs).det ≠ 0
  let n := Nat.findGreatest P m
  have possible : P 0 := by
    refine ⟨Fin.elim0,Fin.elim0,?_⟩
    simp
  have hn : n ≤ m := Nat.findGreatest_le _
  obtain ⟨rows,cols,hdet⟩ := Nat.findGreatest_spec (P:=P) (Nat.zero_le m) possible
  have ci : Function.Injective cols := squareColsInject hdet
  have more : ∃ c, ∀ i, cols i ≠ c := by
    by_contra no
    have surj : Function.Surjective cols := by
      intro c
      by_contra none
      exact no ⟨c,fun i eq => none ⟨i,eq⟩⟩
    have bound := Fintype.card_le_of_surjective cols surj
    simp only [Fintype.card_fin] at bound
    omega
  obtain ⟨c0,unused⟩ := more
  let full : Fin (n+1) → C := Fin.cases c0 cols
  have fi : Function.Injective full := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      rfl
    · intro h
      exact (unused j h.symm).elim
    · intro h
      exact (unused i h).elim
    · intro h
      exact congrArg Fin.succ (ci h)
  let minor (i : Fin (n+1)) := square a rows (fun j => full (i.succAbove j))
  let cofactor (i : Fin (n+1)) := (-1 : ℤ)^(i : ℕ) * (minor i).det
  let v (c : C) := ∑ i : Fin (n+1), if full i = c then cofactor i else 0
  have vFull (i : Fin (n+1)) : v (full i) = cofactor i := by
    unfold v
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      have diff : full j ≠ full i := fun h => ne (fi h)
      simp [diff]
    · simp
  have cofactorZero : cofactor 0 = (square a rows cols).det := by
    have eq : minor 0 = square a rows cols := by
      ext i j
      simp [minor,square,full]
    simp [cofactor,eq]
  have minorBound (i : Fin (n+1)) : |cofactor i| ≤ ((m.factorial * k^m : ℕ) : ℤ) := by
    have bd := determinantBound (minor i) k (fun j l => ha (rows j) (full (i.succAbove l)))
    simp only [cofactor,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine bd.trans ?_
    exact_mod_cast Nat.mul_le_mul (Nat.factorial_le hn) (Nat.pow_le_pow_right (by omega) hn)
  refine ⟨v,⟨full 0,by rwa [vFull,cofactorZero]⟩,?_,?_⟩
  · intro c
    by_cases inFull : ∃ i, full i = c
    · obtain ⟨i,rfl⟩ := inFull
      rw [vFull]
      exact minorBound i
    · have eq : v c = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact ite_eq_right (fun h => inFull ⟨i,h⟩)
      rw [eq,abs_zero]
      exact Int.natCast_nonneg _
  · intro r
    let rowsUp : Fin (n+1) → R := Fin.cases r rows
    let board := square a rowsUp full
    have hboard : board.det = 0 := by
      by_contra nz
      by_cases cap : n+1 ≤ m
      · have lb : n+1 ≤ n := Nat.le_findGreatest (P:=P) cap ⟨rowsUp,full,nz⟩
        omega
      · have sz := Fintype.card_le_of_injective rowsUp (squareRowsInject nz)
        simp only [Fintype.card_fin] at sz
        omega
    calc
      (∑ c, a r c * v c) = ∑ i : Fin (n+1), a r (full i) * cofactor i := by
        unfold v
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single (full i)]
        · simp
        · intro j _ ne
          simp [ne.symm]
        · simp
      _ = board.det := by
        rw [Matrix.det_succ_row_zero]
        apply Finset.sum_congr rfl
        intro i _
        have eq : board.submatrix Fin.succ i.succAbove = minor i := rfl
        rw [eq]
        change a r (full i) * ((-1 : ℤ)^(i : ℕ) * (minor i).det) =
          (-1 : ℤ)^(i : ℕ) * a r (full i) * (minor i).det
        ring
      _ = 0 := hboard

theorem reportsOfRaw {k r : ℕ} (E : Edges k r) (p : Fin k → ℕ) (q : Fin r → ℕ)
    (e : Equiv.Perm (Fin k)) (h : Bits k → ℕ) (pair : ∀ i, paired E i (e i))
    (exactRaw : ∀ X, (h X : ℤ) = raw E p q e X) :
    reports E p q (Finset.univ.sum p) h := by
  intro X
  constructor
  · refine ⟨purchased e X,hidden E e X,admissible E e pair (fun _ hx => hx),?_⟩
    have split' := sumLeftSplit p e (purchased e X)
    rw [omitsPurchased] at split'
    have hg := exactRaw X
    unfold raw at hg
    omega
  · intro A B ok
    obtain ⟨sub,inc⟩ := required E e pair ok
    have hh : (hidden E e (omits e A)).sum q ≤ B.sum q :=
      Finset.sum_le_sum_of_subset inc
    have hl := sumLeftSplit p e A
    have single (i : Fin k) : 0 ≤ raw E p q e {i} := by
      rw [← exactRaw]
      exact Int.natCast_nonneg _
    have hm := rawMono E p q e single sub
    rw [← exactRaw X] at hm
    unfold raw at hm
    omega

section Build
variable {k r : ℕ}

noncomputable def buildEdges (t : Fin r → Bits k) : Edges k r := by
  classical
  exact Finset.univ.filter (fun x => x.2.elim (fun i => x.1 = i) (fun b => x.1 ∈ t b))

theorem buildPair (t : Fin r → Bits k) (i : Fin k) :
    paired (buildEdges t) i ((Equiv.refl (Fin k)) i) := by
  constructor
  · simp [buildEdges]
  · intro j hj
    exact (by simpa [buildEdges] using hj : i = j).symm

theorem buildNbr (t : Fin r → Bits k) (b : Fin r) :
    nbr (buildEdges t) (Equiv.refl (Fin k)) b = t b := by
  ext i
  simp [nbr,buildEdges]

def natSelect (T : Bits k) (i : Fin k) : ℕ := if i ∈ T then 1 else 0

def linearSelect (T : Bits k) (i : Fin k) : ℤ :=
  if T.card = 1 then select T i else 0

def natLinearSelect (T : Bits k) (i : Fin k) : ℕ :=
  if T.card = 1 then natSelect T i else 0

theorem castSelect (T : Bits k) (i : Fin k) : (natSelect T i : ℤ) = select T i := by
  unfold natSelect select
  split <;> rfl

theorem castLinearSelect (T : Bits k) (i : Fin k) :
    (natLinearSelect T i : ℤ) = linearSelect T i := by
  unfold natLinearSelect linearSelect
  split
  · exact castSelect T i
  · rfl

def buildCost (t : Fin r → Bits k) (q : Fin r → ℕ) (i : Fin k) : ℕ :=
  (∑ b, q b * natSelect (t b) i) + ∑ b, q b * natLinearSelect (t b) i

theorem buildNet (t : Fin r → Bits k) (q : Fin r → ℕ) (i : Fin k) :
    net (buildEdges t) (buildCost t q) q (Equiv.refl (Fin k)) i =
      ∑ b, (q b : ℤ) * linearSelect (t b) i := by
  unfold net buildCost
  simp only [Equiv.refl_apply,buildNbr]
  push_cast
  simp only [castSelect,castLinearSelect]
  ring

theorem splitAtom (T X : Bits k) :
    X.sum (linearSelect T) + hinge T X = (referenceAtom T X : ℤ) := by
  by_cases one : T.card = 1
  · have hh : (T ∩ X).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans one.le
    have hc : (T ∩ X).card - 1 = 0 := by omega
    have eq : linearSelect T = select T := by funext i; simp [linearSelect,one]
    simp only [eq,ite_eq_left one,sumSelect,hinge,hc,Int.natCast_zero,add_zero,referenceAtom]
  · have eq : linearSelect T = fun _ => 0 := by funext i; simp [linearSelect,one]
    simp [eq,hinge,referenceAtom,one]

theorem buildRaw (t : Fin r → Bits k) (q : Fin r → ℕ) (X : Bits k) :
    raw (buildEdges t) (buildCost t q) q (Equiv.refl (Fin k)) X =
      ((∑ b, q b * referenceAtom (t b) X : ℕ) : ℤ) := by
  rw [rawAsHinges]
  simp_rw [buildNet,buildNbr]
  push_cast
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum,← mul_add,splitAtom]

end Build

def supportEval {k : ℕ} (C : Finset (Bits k)) (w : Bits k → ℕ) (X : Bits k) : ℕ :=
  ∑ T ∈ C, w T * referenceAtom T X

theorem supportReports {k : ℕ} (C : Finset (Bits k)) (w : Bits k → ℕ) :
    ∃ (r : ℕ) (E : Edges k r) (p : Fin k → ℕ) (q : Fin r → ℕ) (c : ℕ),
      reports E p q c (supportEval C w) := by
  classical
  let e := C.equivFin.symm
  let t (j : Fin C.card) := (e j).val
  let q (j : Fin C.card) := w (t j)
  let p := buildCost t q
  refine ⟨C.card,buildEdges t,p,q,Finset.univ.sum p,?_⟩
  apply reportsOfRaw (buildEdges t) p q (Equiv.refl (Fin k)) (supportEval C w) (buildPair t)
  intro X
  rw [buildRaw]
  have eq : (∑ j : Fin C.card, q j * referenceAtom (t j) X) =
      ∑ T : C, w T.val * referenceAtom T.val X :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have eq' := Finset.sum_coe_sort (s:=C) (f:=fun T => w T * referenceAtom T X)
  exact congrArg Int.ofNat ((eq.trans eq').symm)

theorem supportEmpty {k : ℕ} (C : Finset (Bits k)) (w : Bits k → ℕ) : supportEval C w ∅ = 0 := by
  simp [supportEval,referenceAtom]

def recognition {k : ℕ} (g : Bits k → ℕ) (Q : Finset (Bits k)) : Prop :=
  ∀ (r : ℕ) (h : Bits k → ℕ),
    (∃ (E : Edges k r) (p : Fin k → ℕ) (q : Fin r → ℕ) (c : ℕ), reports E p q c h) →
    h ∅ = 0 → (∀ X ∈ Q, h X = g X) → ∀ X, h X = g X

def columns (k s : ℕ) : Finset (Bits k) := insert Finset.univ (probes k s)

theorem topNotProbe {k s : ℕ} (hk : s < k) : (Finset.univ : Bits k) ∉ probes k s := by
  intro h
  have size := (Finset.mem_filter.mp h).2.2
  simp only [Finset.card_univ,Fintype.card_fin] at size
  exact not_le_of_gt hk size

theorem colCard {k s : ℕ} (hk : s < k) : (columns k s).card = (probes k s).card + 1 :=
  Finset.card_insert_of_notMem (topNotProbe hk)

theorem magBound {k : ℕ} (s : ℕ) (u : Bits k → ℕ) (X : Bits k) :
    magnitude s u X ≤ magnitude s u Finset.univ := by
  apply Finset.sum_le_sum
  intro T _
  apply Nat.mul_le_mul_left
  apply Nat.choose_le_choose
  apply Nat.sub_le_sub_right
  exact Finset.card_le_card (Finset.inter_subset_inter (fun _ h => h) (Finset.subset_univ X))

theorem upperProbe {k s : ℕ} (hs : 1 ≤ s) (w : Bits k → ℕ) (wp : ∀ i, 0 < w {i}) :
    recognition (reference s w) (columns k s) := by
  intro r h host hz agree
  obtain ⟨E,p,q,c,spec⟩ := host
  have sm (X : Bits k) (xs : X.card ≤ s) : h X = reference s w X := by
    by_cases empty : X = ∅
    · subst X
      rw [hz,refEmpty]
    · have xp : X ∈ probes k s := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty), xs⟩
      exact agree X (Finset.mem_insert_of_mem xp)
  obtain ⟨u,hu⟩ := coverResidual hs w wp h spec hz sm
  have top := hu Finset.univ
  have exact' := agree Finset.univ (Finset.mem_insert_self _ _)
  have z : magnitude s u Finset.univ = 0 := by split at top <;> omega
  intro X
  have bounded := magBound s u X
  have mz : magnitude s u X = 0 := by omega
  have x := hu X
  split at x <;> omega

theorem coefZero {k : ℕ} (a : Bits k → ℤ) (vanish : ∀ X, truncated k a X = 0) :
    ∀ A, a A = 0 := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have size : A.card ≤ k := by simpa using (Finset.card_le_univ A)
    have mem : A ∈ truncDom k A :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h),size⟩
    have h : (truncDom k A).sum a = 0 := vanish A
    rw [Finset.sum_eq_single_of_mem A mem] at h
    · exact h
    · intro B hb ne
      exact ih B (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1,ne⟩)

theorem coefSubset {k : ℕ} {T A : Bits k} (hn : referenceCoef T A ≠ 0) : A ⊆ T := by
  unfold referenceCoef at hn
  split at hn
  · unfold linCoef at hn
    have ac : A.card = 1 := by by_contra no; exact hn (ite_eq_right no)
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp ac
    apply Finset.singleton_subset_iff.mpr
    by_contra hi
    exact hn (by simp [select,hi])
  · unfold hingeCoef at hn
    by_contra no
    exact hn (by simp [no])

theorem coefDiagonal {k : ℕ} {T : Bits k} (pos : 0 < T.card) : referenceCoef T T ≠ 0 := by
  by_cases hc : T.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    simp [referenceCoef,linCoef,select]
  · have two : 2 ≤ T.card := by omega
    simp [referenceCoef,hc,hingeCoef,two]

theorem distinctAtoms {k : ℕ} (hk : 1 ≤ k) (C : Finset (Bits k))
    (cp : ∀ T ∈ C, 0 < T.card) (v : Bits k → ℤ)
    (nonzero : ∃ T ∈ C, v T ≠ 0) :
    ¬ ∀ X : Bits k, (∑ T ∈ C, v T * (referenceAtom T X : ℤ)) = 0 := by
  intro all
  let live := C.filter (fun T => v T ≠ 0)
  have liveNonempty : live.Nonempty := by
    obtain ⟨T,ht,hv⟩ := nonzero
    exact ⟨T,Finset.mem_filter.mpr ⟨ht,hv⟩⟩
  obtain ⟨A,inLive,larget⟩ := Finset.exists_max_image live Finset.card liveNonempty
  obtain ⟨inC,notZero⟩ := Finset.mem_filter.mp inLive
  let a (S : Bits k) := ∑ T ∈ C, v T * referenceCoef T S
  have vanish (X : Bits k) : truncated k a X = 0 := by
    unfold a
    rw [truncSum]
    calc
      _ = ∑ T ∈ C, v T * (referenceAtom T X : ℤ) := by
        apply Finset.sum_congr rfl
        intro T _
        rw [referenceTrunc k hk T X (by simpa using (Finset.card_le_univ T))]
      _ = 0 := all X
  have eq := coefZero a vanish A
  unfold a at eq
  rw [Finset.sum_eq_single_of_mem A inC] at eq
  · exact mul_ne_zero notZero (coefDiagonal (cp A inC)) eq
  · intro T ht ne
    by_cases nz : v T = 0
    · simp [nz]
    · have z : referenceCoef T A = 0 := by
        by_contra nz'
        have sub := coefSubset nz'
        have sz := larget T (Finset.mem_filter.mpr ⟨ht,nz⟩)
        exact ne (Finset.eq_of_subset_of_card_le sub sz).symm
      simp [z]

def extendWeights {k : ℕ} (C : Finset (Bits k)) (v : C → ℤ) (T : Bits k) : ℤ :=
  if h : T ∈ C then v ⟨T,h⟩ else 0

theorem extendWeightsMem {k : ℕ} (C : Finset (Bits k)) (v : C → ℤ) {T : Bits k} (h : T ∈ C) :
    extendWeights C v T = v ⟨T,h⟩ := by simp [extendWeights,h]

def uniform {k : ℕ} (s : ℕ) : Bits k → ℕ :=
  reference s (fun _ => 1 + (probes k s).card.factorial * k^(probes k s).card)

theorem lowerProbe {k s : ℕ} (hs : 1 ≤ s) (hk : s < k) (Q : Finset (Bits k))
    (short : Q.card ≤ (probes k s).card) : ¬ recognition (uniform s) Q := by
  classical
  intro certified
  let C := columns k s
  let m := (probes k s).card
  let N := m.factorial * k^m
  let U : Bits k := Finset.univ
  have hu : U ∈ C := Finset.mem_insert_self _ _
  let u0 : C := ⟨U,hu⟩
  have kpos : 1 ≤ k := by omega
  let a (X : Q) (T : C) : ℤ := referenceAtom T.val X.val
  have aBound (X : Q) (T : C) : |a X T| ≤ (k : ℤ) := by
    have hc : (T.val ∩ X.val).card ≤ k := by simpa using (Finset.card_le_univ (T.val ∩ X.val))
    have hn : referenceAtom T.val X.val ≤ k := by
      unfold referenceAtom
      split <;> omega
    simpa [a] using (Int.ofNat_le.mpr hn)
  have rc : Fintype.card Q ≤ m := (Fintype.card_coe Q).symm ▸ short
  have cc : m < Fintype.card C := by rw [Fintype.card_coe]; exact (colCard hk).symm ▸ Nat.lt_succ_self m
  obtain ⟨v,vNZ,vBound,vNull⟩ := boundedNull m k kpos rc cc a aBound
  let sign : ℤ := if v u0 < 0 then -1 else 1
  let d (T : C) := sign * v T
  let delta := extendWeights C d
  have dmem (T : Bits k) (ht : T ∈ C) : delta T = d ⟨T,ht⟩ := extendWeightsMem C d ht
  have signAbs : |sign| = 1 := by unfold sign; split <;> simp
  have snz : sign ≠ 0 := by intro eq; simp [eq] at signAbs
  have dp : 0 ≤ d u0 := by
    by_cases neg : v u0 < 0
    · simpa [d,sign,neg] using neg_nonneg.mpr (le_of_lt neg)
    · simpa [d,sign,neg] using le_of_not_gt neg
  have dz : ∃ T ∈ C, delta T ≠ 0 := by
    obtain ⟨T,hT⟩ := vNZ
    refine ⟨T.val,T.property,?_⟩
    rw [dmem T.val T.property]
    exact mul_ne_zero snz hT
  have dcap (T : C) : |d T| ≤ (N : ℤ) := by
    change |sign * v T| ≤ (N : ℤ)
    rw [abs_mul,signAbs,one_mul]
    exact vBound T
  let base (T : Bits k) : ℕ := if T = U then 0 else 1+N
  let w (T : Bits k) : ℕ := ((base T : ℤ) + delta T).toNat
  have wCast (T : Bits k) (ht : T ∈ C) : (w T : ℤ) = (base T : ℤ) + delta T := by
    apply Int.toNat_of_nonneg
    by_cases top : T = U
    · subst T
      simpa [base,delta,extendWeightsMem C d hu,u0] using dp
    · rw [dmem T ht]
      have lower := (abs_le.mp (dcap ⟨T,ht⟩)).1
      have bv : base T = 1+N := ite_eq_right top
      rw [bv]
      omega
  have baseline (X : Bits k) : supportEval C base X = uniform s X := by
    unfold supportEval C columns uniform reference
    rw [Finset.sum_insert (topNotProbe hk)]
    simp only [base,U,ite_eq_left rfl,zero_mul,zero_add]
    apply Finset.sum_congr rfl
    intro T ht
    have ne : T ≠ (Finset.univ : Bits k) := by
      intro eq
      exact topNotProbe hk (eq ▸ ht)
    rw [ite_eq_right ne]
  let h := supportEval C w
  have difference (X : Bits k) : (h X : ℤ) = (uniform s X : ℤ) +
      ∑ T ∈ C, delta T * (referenceAtom T X : ℤ) := by
    rw [← baseline X]
    unfold h supportEval
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T ht
    rw [wCast T ht,add_mul]
  have null (X : Bits k) (hx : X ∈ Q) :
      (∑ T ∈ C, delta T * (referenceAtom T X : ℤ)) = 0 := by
    rw [← Finset.sum_coe_sort (s:=C) (f:=fun T => delta T * (referenceAtom T X : ℤ))]
    calc
      _ = ∑ T : C, sign * (a ⟨X,hx⟩ T * v T) := by
        apply Finset.sum_congr rfl
        intro T _
        rw [dmem T.val T.property]
        unfold d a
        ring
      _ = 0 := by rw [← Finset.mul_sum,vNull,mul_zero]
  have onProbes (X : Bits k) (hx : X ∈ Q) : h X = uniform s X := by
    have eq := difference X
    rw [null X hx,add_zero] at eq
    exact Int.ofNat_inj.mp eq
  obtain ⟨r,E,p,q,c,rep⟩ := supportReports C w
  have equal := certified r h ⟨E,p,q,c,rep⟩ (supportEmpty C w) onProbes
  have cp (T : Bits k) (ht : T ∈ C) : 0 < T.card := by
    rcases Finset.mem_insert.mp ht with eq | ht'
    · subst T
      simpa [U] using (show 0 < k by omega)
    · exact (Finset.mem_filter.mp ht').2.1
  apply distinctAtoms kpos C cp delta dz
  intro X
  have eq := difference X
  rw [equal X] at eq
  omega

theorem probeThreshold {k s : ℕ} (hs : 1 ≤ s) (hk : s < k) (b : ℕ) :
    (∃ Q : Finset (Bits k), Q.card ≤ b ∧ recognition (uniform s) Q) ↔
      (probes k s).card + 1 ≤ b := by
  constructor
  · rintro ⟨Q,hq,cert⟩
    by_contra no
    exact lowerProbe hs hk Q (by omega) cert
  · intro scale
    refine ⟨columns k s,(colCard hk).trans_le scale,?_⟩
    apply upperProbe hs
    intro i
    omega

end PEqualNP.Outside.L_lib_2712_aux

open PEqualNP.Outside.L_lib_2712_aux in

theorem PEqualNP.Outside.L_lib_2712 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k s : ℕ, 1 ≤ s → s < k →
  let S := Finset (Fin k)
  let host := fun (l r : ℕ) (g : S → ℕ) =>
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : S,
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
        (∃ A B, legal A B ∧ cost A B + g X = c) ∧
          ∀ A B, legal A B → c ≤ cost A B + g X
  let small := (Finset.univ : S).powerset.filter (fun T => 0 < T.card ∧ T.card ≤ s)
  let atom := fun (T X : S) =>
    if T.card = 1 then (T ∩ X).card else (T ∩ X).card - 1
  let m := small.card
  let B := 1 + Nat.factorial m * k^m
  let g := fun X : S => ∑ T ∈ small, B * atom T X
  ∀ b : ℕ,
    (∃ Q : Finset S, Q.card ≤ b ∧
      ∀ (r : ℕ) (h : S → ℕ), host k r h → h ∅ = 0 →
        (∀ X ∈ Q, h X = g X) → ∀ X : S, h X = g X) ↔ m+1 ≤ b := by
  classical
  dsimp only
  intro k s hs hk b
  convert probeThreshold hs hk b using 1 <;>
    simp only [recognition,reports,legal,uniform,reference,referenceAtom,probes] <;>
    congr!
