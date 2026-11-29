import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2711_aux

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

end PEqualNP.Outside.L_lib_2711_aux

open PEqualNP.Outside.L_lib_2711_aux in

theorem PEqualNP.Outside.L_lib_2711 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  ∀ w : S → ℕ, (∀ i : Fin k, 0 < w {i}) →
    let g := fun X : S => ∑ T ∈ small, w T * atom T X
    ∀ (r : ℕ) (h : S → ℕ), host k r h → h ∅ = 0 →
      (∀ X ∈ small, h X = g X) →
        ∃ u : S → ℕ, ∀ X : S,
          let e := ∑ T ∈ (Finset.univ : S).powerset,
            u T * Nat.choose ((T ∩ X).card - 1) s
          if s % 2 = 1 then h X = g X + e else g X = h X + e := by
  classical
  dsimp only
  intro k s hs hsk w pos r h has hz agree
  obtain ⟨E,p,q,c,spec⟩ := has
  have ag (X : Bits k) (xs : X.card ≤ s) : h X = reference s w X := by
    by_cases empty : X = ∅
    · subst X
      rw [hz,refEmpty]
    · have eq := agree X ((@Finset.mem_filter (Bits k) (fun T => 0 < T.card ∧ T.card ≤ s)
        (fun _ => Classical.propDecidable _) _ X).mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty),xs⟩)
      convert eq using 1 <;> simp only [reference,probes,referenceAtom] <;>
        congr! <;> exact Subsingleton.elim _ _
  obtain ⟨u,hu⟩ := coverResidual hs w pos h spec hz ag
  refine ⟨u,fun X => ?_⟩
  convert hu X using 1 <;> simp only [reference,probes,referenceAtom,magnitude] <;>
    congr! <;> exact Subsingleton.elim _ _
