import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2453

abbrev Pt := Nat × Nat

def Below (x y : Pt) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2

theorem below_refl (x : Pt) : Below x x := ⟨le_rfl, le_rfl⟩

theorem below_trans {x y z : Pt} (hxy : Below x y) (hyz : Below y z) : Below x z :=
  ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

def Fits (B Y N I : Finset Pt) : Prop :=
  I ⊆ B ∧ Y ⊆ I ∧ Disjoint N I ∧ ∀ x ∈ B, ∀ y ∈ I, Below x y → x ∈ I

noncomputable def Unsure (B Y N : Finset Pt) : Nat := by
  classical
  exact (B.filter (fun x => ∃ I J : Finset Pt,
    Fits B Y N I ∧ Fits B Y N J ∧ x ∈ I ∧ x ∉ J)).card

noncomputable def Down (B Y : Finset Pt) : Finset Pt := by
  classical
  exact B.filter (fun p => ∃ y ∈ Y, Below p y)

noncomputable def Up (B N : Finset Pt) : Finset Pt := by
  classical
  exact B.filter (fun z => ∃ n ∈ N, Below n z)

theorem mem_down {B Y : Finset Pt} {p : Pt} :
    p ∈ Down B Y ↔ p ∈ B ∧ ∃ y ∈ Y, Below p y := by
  classical
  simp [Down, Finset.mem_filter]

theorem mem_up {B N : Finset Pt} {z : Pt} :
    z ∈ Up B N ↔ z ∈ B ∧ ∃ n ∈ N, Below n z := by
  classical
  simp [Up, Finset.mem_filter]

theorem up_subset (B N : Finset Pt) : Up B N ⊆ B := by
  intro z hz
  exact (mem_up.mp hz).1

theorem down_fits {B Y N : Finset Pt} (hY : Y ⊆ B)
    (hsep : ∀ z ∈ N, ∀ y ∈ Y, ¬ Below z y) : Fits B Y N (Down B Y) := by
  unfold Fits
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (mem_down.mp hp).1
  · intro y hy
    exact mem_down.mpr ⟨hY hy, y, hy, below_refl y⟩
  · rw [Finset.disjoint_left]
    intro z hzN hzI
    obtain ⟨-, y, hy, hzy⟩ := mem_down.mp hzI
    exact hsep z hzN y hy hzy
  · intro x hxB y hyI hxy
    obtain ⟨-, y', hy', hyy'⟩ := mem_down.mp hyI
    exact mem_down.mpr ⟨hxB, y', hy', below_trans hxy hyy'⟩

theorem min_subset_fits {B Y N I : Finset Pt} (hI : Fits B Y N I) : Down B Y ⊆ I := by
  intro x hx
  obtain ⟨hxB, y, hy, hxy⟩ := mem_down.mp hx
  exact hI.2.2.2 x hxB y (hI.2.1 hy) hxy

theorem max_fits {B Y N : Finset Pt} (hY : Y ⊆ B) (hN : N ⊆ B)
    (hsep : ∀ z ∈ N, ∀ y ∈ Y, ¬ Below z y) : Fits B Y N (B \ Up B N) := by
  unfold Fits
  refine ⟨Finset.sdiff_subset, ?_, ?_, ?_⟩
  · intro y hy
    refine Finset.mem_sdiff.mpr ⟨hY hy, ?_⟩
    intro hyUp
    obtain ⟨-, z, hzN, hzy⟩ := mem_up.mp hyUp
    exact hsep z hzN y hy hzy
  · rw [Finset.disjoint_left]
    intro z hzN hzI
    obtain ⟨-, hzUp⟩ := Finset.mem_sdiff.mp hzI
    exact hzUp (mem_up.mpr ⟨hN hzN, z, hzN, below_refl z⟩)
  · intro x hxB y hyI hxy
    obtain ⟨hyB, hyUp⟩ := Finset.mem_sdiff.mp hyI
    refine Finset.mem_sdiff.mpr ⟨hxB, ?_⟩
    intro hxUp
    obtain ⟨-, n, hnN, hnx⟩ := mem_up.mp hxUp
    exact hyUp (mem_up.mpr ⟨hyB, n, hnN, below_trans hnx hxy⟩)

theorem fits_subset_max {B Y N I : Finset Pt} (hN : N ⊆ B) (hI : Fits B Y N I) :
    I ⊆ B \ Up B N := by
  intro x hx
  have hxB : x ∈ B := hI.1 hx
  refine Finset.mem_sdiff.mpr ⟨hxB, ?_⟩
  intro hxUp
  obtain ⟨-, n, hnN, hnx⟩ := mem_up.mp hxUp
  have hnI : n ∈ I := hI.2.2.2 n (hN hnN) x hx hnx
  have hnNI : n ∉ I := (Finset.disjoint_left.mp hI.2.2.1) hnN
  exact hnNI hnI

theorem fits_exists_iff {B Y N : Finset Pt} (hY : Y ⊆ B) (hN : N ⊆ B) :
    (∃ I, Fits B Y N I) ↔ ∀ z ∈ N, ∀ y ∈ Y, ¬ Below z y := by
  constructor
  · rintro ⟨I, hI⟩ z hzN y hyY hzy
    have hyI : y ∈ I := hI.2.1 hyY
    have hzI : z ∈ I := hI.2.2.2 z (hN hzN) y hyI hzy
    have hzNI : z ∉ I := (Finset.disjoint_left.mp hI.2.2.1) hzN
    exact hzNI hzI
  · intro hsep
    exact ⟨Down B Y, down_fits hY hsep⟩

theorem unsure_eq {B Y N : Finset Pt} (hY : Y ⊆ B) (hN : N ⊆ B)
    (h : ∃ I, Fits B Y N I) :
    Unsure B Y N = ((B \ Up B N) \ (Down B Y)).card := by
  classical
  have hsep : ∀ z ∈ N, ∀ y ∈ Y, ¬ Below z y := (fits_exists_iff hY hN).mp h
  have hmin : Fits B Y N (Down B Y) := down_fits hY hsep
  have hmax : Fits B Y N (B \ Up B N) := max_fits hY hN hsep
  unfold Unsure
  congr 1
  ext x
  constructor
  · intro hx
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
    obtain ⟨I, J, hI, hJ, hxI, hxJ⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxB, ?_⟩, ?_⟩
    · intro hxUp
      exact (Finset.mem_sdiff.mp (fits_subset_max hN hI hxI)).2 hxUp
    · intro hxMin
      exact hxJ (min_subset_fits hJ hxMin)
  · intro hx
    obtain ⟨hxMax, hxMin⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxB, hxUp⟩ := Finset.mem_sdiff.mp hxMax
    exact Finset.mem_filter.mpr ⟨hxB, B \ Up B N, Down B Y, hmax, hmin,
      Finset.mem_sdiff.mpr ⟨hxB, hxUp⟩, hxMin⟩

theorem unsure_card {B Y N : Finset Pt} (hY : Y ⊆ B) (hN : N ⊆ B)
    (h : ∃ I, Fits B Y N I) :
    Unsure B Y N + (Down B Y).card + (Up B N).card = B.card := by
  classical
  have hsep : ∀ z ∈ N, ∀ y ∈ Y, ¬ Below z y := (fits_exists_iff hY hN).mp h
  have hmin : Fits B Y N (Down B Y) := down_fits hY hsep
  have hsub : Down B Y ⊆ B \ Up B N := fits_subset_max hN hmin
  have hUns : Unsure B Y N = ((B \ Up B N) \ (Down B Y)).card := unsure_eq hY hN h
  have h1 : (B \ Up B N).card = B.card - (Up B N).card :=
    Finset.card_sdiff_of_subset (up_subset B N)
  have h2 : ((B \ Up B N) \ (Down B Y)).card
      = (B \ Up B N).card - (Down B Y).card :=
    Finset.card_sdiff_of_subset hsub
  have h3 : (Down B Y).card ≤ (B \ Up B N).card := Finset.card_le_card hsub
  have h4 : (Up B N).card ≤ B.card := Finset.card_le_card (up_subset B N)
  have h5 : (Down B Y).card ≤ B.card - (Up B N).card := by omega
  rw [hUns, h2, h1]
  omega

open Finset

def blockDown (k l : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Icc (k * (p.1 - 1) + 1) (k * p.1)) ×ˢ (Icc (l * (p.2 - 1) + 1) (l * p.2))

def blockUp (k l : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Ico (k * p.1) (k * (p.1 + 1))) ×ˢ (Ico (l * p.2) (l * (p.2 + 1)))

def tileDown (k l : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.biUnion (fun p => blockDown k l p)

def tileUp (k l : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.biUnion (fun p => blockUp k l p)

theorem mem_blockDown (k l : ℕ) (p w : ℕ × ℕ) :
    w ∈ blockDown k l p ↔
      k * (p.1 - 1) < w.1 ∧ w.1 ≤ k * p.1 ∧
        l * (p.2 - 1) < w.2 ∧ w.2 ≤ l * p.2 := by
  simp only [blockDown, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by omega, h2, by omega, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by omega, h2⟩, by omega, h4⟩

theorem mem_tileDown (k l : ℕ) (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ) :
    w ∈ tileDown k l S ↔
      ∃ p ∈ S, k * (p.1 - 1) < w.1 ∧ w.1 ≤ k * p.1 ∧
        l * (p.2 - 1) < w.2 ∧ w.2 ≤ l * p.2 := by
  simp only [tileDown, Finset.mem_biUnion, mem_blockDown]

theorem mem_blockUp (k l : ℕ) (p w : ℕ × ℕ) :
    w ∈ blockUp k l p ↔
      k * p.1 ≤ w.1 ∧ w.1 < k * (p.1 + 1) ∧
        l * p.2 ≤ w.2 ∧ w.2 < l * (p.2 + 1) := by
  simp only [blockUp, Finset.mem_product, Finset.mem_Ico, and_assoc]

theorem mem_tileUp (k l : ℕ) (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ) :
    w ∈ tileUp k l S ↔
      ∃ p ∈ S, k * p.1 ≤ w.1 ∧ w.1 < k * (p.1 + 1) ∧
        l * p.2 ≤ w.2 ∧ w.2 < l * (p.2 + 1) := by
  simp only [tileUp, Finset.mem_biUnion, mem_blockUp]

theorem blockDown_card {k l : ℕ} {p : ℕ × ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hp : 1 ≤ p.1) (hq : 1 ≤ p.2) :
    (blockDown k l p).card = k * l := by
  have h1 : k * p.1 = k * (p.1 - 1) + k := by
    conv_lhs => rw [← Nat.sub_add_cancel hp]
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : l * p.2 = l * (p.2 - 1) + l := by
    conv_lhs => rw [← Nat.sub_add_cancel hq]
    rw [Nat.mul_add, Nat.mul_one]
  have e1 : k * p.1 + 1 - (k * (p.1 - 1) + 1) = k := by omega
  have e2 : l * p.2 + 1 - (l * (p.2 - 1) + 1) = l := by omega
  simp only [blockDown, Finset.card_product, Nat.card_Icc, e1, e2]

theorem blockUp_card (k l : ℕ) (p : ℕ × ℕ) :
    (blockUp k l p).card = k * l := by
  have h1 : k * (p.1 + 1) = k * p.1 + k := by
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : l * (p.2 + 1) = l * p.2 + l := by
    rw [Nat.mul_add, Nat.mul_one]
  have e1 : k * (p.1 + 1) - k * p.1 = k := by omega
  have e2 : l * (p.2 + 1) - l * p.2 = l := by omega
  simp only [blockUp, Finset.card_product, Nat.card_Ico, e1, e2]

theorem disjoint_blockDown {k l : ℕ} {p q : ℕ × ℕ} (hpq : p ≠ q) :
    Disjoint (blockDown k l p) (blockDown k l q) := by
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext h.1 h.2)
  rw [blockDown, blockDown]
  rcases hne with h1 | h2
  · rw [Finset.disjoint_product]
    left
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_Icc] at hw1 hw2
    rcases Nat.lt_or_gt_of_ne h1 with hlt | hlt
    · have hle : k * p.1 ≤ k * (q.1 - 1) := Nat.mul_le_mul_left k (by omega)
      omega
    · have hle : k * q.1 ≤ k * (p.1 - 1) := Nat.mul_le_mul_left k (by omega)
      omega
  · rw [Finset.disjoint_product]
    right
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_Icc] at hw1 hw2
    rcases Nat.lt_or_gt_of_ne h2 with hlt | hlt
    · have hle : l * p.2 ≤ l * (q.2 - 1) := Nat.mul_le_mul_left l (by omega)
      omega
    · have hle : l * q.2 ≤ l * (p.2 - 1) := Nat.mul_le_mul_left l (by omega)
      omega

theorem disjoint_blockUp {k l : ℕ} {p q : ℕ × ℕ} (hpq : p ≠ q) :
    Disjoint (blockUp k l p) (blockUp k l q) := by
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext h.1 h.2)
  rw [blockUp, blockUp]
  rcases hne with h1 | h2
  · rw [Finset.disjoint_product]
    left
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_Ico] at hw1 hw2
    rcases Nat.lt_or_gt_of_ne h1 with hlt | hlt
    · have hle : k * (p.1 + 1) ≤ k * q.1 := Nat.mul_le_mul_left k (by omega)
      omega
    · have hle : k * (q.1 + 1) ≤ k * p.1 := Nat.mul_le_mul_left k (by omega)
      omega
  · rw [Finset.disjoint_product]
    right
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_Ico] at hw1 hw2
    rcases Nat.lt_or_gt_of_ne h2 with hlt | hlt
    · have hle : l * (p.2 + 1) ≤ l * q.2 := Nat.mul_le_mul_left l (by omega)
      omega
    · have hle : l * (q.2 + 1) ≤ l * p.2 := Nat.mul_le_mul_left l (by omega)
      omega

theorem tileDown_card {k l : ℕ} {S : Finset (ℕ × ℕ)} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    (tileDown k l S).card = k * l * S.card := by
  rw [tileDown, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun p hp => blockDown_card hk hl (hS p hp).1 (hS p hp).2)]
    rw [Finset.sum_const_nat (fun p hp => rfl)]
    ring
  · intro p hp q hq hpq
    exact disjoint_blockDown hpq

theorem tileUp_card (k l : ℕ) (S : Finset (ℕ × ℕ)) :
    (tileUp k l S).card = k * l * S.card := by
  rw [tileUp, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun p _ => blockUp_card k l p)]
    rw [Finset.sum_const_nat (fun p hp => rfl)]
    ring
  · intro p _ q _ hpq
    exact disjoint_blockUp hpq

def Board (m n : Nat) : Finset (Nat × Nat) := (Finset.Icc 1 m) ×ˢ (Finset.Icc 1 n)

def Scale (k l : Nat) (p : Nat × Nat) : Nat × Nat := (k*p.1,l*p.2)

theorem inBoard {m n : Nat} {w : Nat × Nat} : w ∈ Board m n ↔
    (1 ≤ w.1 ∧ w.1 ≤ m) ∧ (1 ≤ w.2 ∧ w.2 ≤ n) := by
  simp [Board]

theorem boardCard (m n : Nat) : (Board m n).card = m*n := by
  simp [Board, Nat.card_Icc]

theorem ceil_cell {k x y : Nat} (hk : 0 < k) (hx : 0 < x) (hle : x ≤ k*y) :
    ∃ i, (1 ≤ i ∧ i ≤ y) ∧ k*(i-1) < x ∧ x ≤ k*i := by
  let d := (x-1)/k
  have hmod := Nat.mod_lt (x-1) hk
  have htotal := Nat.mod_add_div (x-1) k
  have hl : k*d < x := by dsimp [d]; omega
  have hu : x ≤ k*(d+1) := by rw [Nat.mul_add, Nat.mul_one]; dsimp [d]; omega
  have hd : d < y := by
    by_contra! hy
    have := Nat.mul_le_mul_left k hy
    omega
  exact ⟨d+1, ⟨Nat.succ_le_succ (Nat.zero_le d),hd⟩, by simpa using hl, hu⟩

theorem floor_cell {m k x y : Nat} (hk : 0 < k) (hle : k*y ≤ x)
    (hh : x ≤ k*(m+1)-1) :
    ∃ i, (y ≤ i ∧ i ≤ m) ∧ k*i ≤ x ∧ x < k*(i+1) := by
  let d := x/k
  have hmod := Nat.mod_lt x hk
  have htotal := Nat.mod_add_div x k
  have hl : k*d ≤ x := by dsimp [d]; omega
  have hu : x < k*(d+1) := by rw [Nat.mul_add, Nat.mul_one]; dsimp [d]; omega
  have hd : y ≤ d := by
    by_contra! hy'
    have := Nat.mul_le_mul_left k (show d+1 ≤ y by omega)
    omega
  have hpos : 0 < k*(m+1) := Nat.mul_pos hk (by omega)
  have hm : d ≤ m := by
    by_contra! hm'
    have := Nat.mul_le_mul_left k (show m+1 ≤ d by omega)
    omega
  exact ⟨d, ⟨hd,hm⟩,hl,hu⟩

theorem axis_lift {k m x : Nat} (hk : 0 < k) (hx : 1 ≤ x ∧ x ≤ m) :
    1 ≤ k*x ∧ k*x ≤ k*(m+1)-1 := by
  have h1 : 0 < k*x := Nat.mul_pos hk hx.1
  have h2 := Nat.mul_le_mul_left k hx.2
  rw [Nat.mul_add,Nat.mul_one]; omega

theorem scaled_subset {s : Finset (Nat × Nat)} {k l m n : Nat} (hk : 0 < k) (hl : 0 < l)
    (hs : s ⊆ Board m n) : s.image (Scale k l) ⊆ Board (k*(m+1)-1) (l*(n+1)-1) := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨ha,hb⟩ := inBoard.mp (hs hp)
  exact inBoard.mpr ⟨axis_lift hk ha,axis_lift hl hb⟩

theorem down_tiles {m n k l : Nat} (hk : 0 < k) (hl : 0 < l)
    {s : Finset Pt} (hs : s ⊆ Board m n) :
    Down (Board (k*(m+1)-1) (l*(n+1)-1)) (s.image (Scale k l)) = tileDown k l (Down (Board m n) s) := by
  classical
  ext w
  rw [mem_tileDown]
  constructor
  · intro hw
    obtain ⟨wb,v,hv,hwv⟩ := Finset.mem_filter.mp hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h1,h2⟩ := inBoard.mp wb
    obtain ⟨a,ha,ha'⟩ := ceil_cell hk h1.1 hwv.1
    obtain ⟨b,hb,hb'⟩ := ceil_cell hl h2.1 hwv.2
    obtain ⟨y1,y2⟩ := inBoard.mp (hs hy)
    have hab : (a,b) ∈ Board m n := inBoard.mpr ⟨⟨ha.1,ha.2.trans y1.2⟩,⟨hb.1,hb.2.trans y2.2⟩⟩
    have hp : (a,b) ∈ Down (Board m n) s := Finset.mem_filter.mpr ⟨hab,y,hy,ha.2,hb.2⟩
    exact ⟨(a,b),hp,ha'.1,ha'.2,hb'.1,hb'.2⟩
  · rintro ⟨p,hp,hpa,hpb,hpc,hpd⟩
    obtain ⟨bp,y,hy,hpy⟩ := Finset.mem_filter.mp hp
    obtain ⟨y1,y2⟩ := inBoard.mp (hs hy)
    have h1 := hpb.trans (Nat.mul_le_mul_left k hpy.1)
    have h2 := hpd.trans (Nat.mul_le_mul_left l hpy.2)
    have wb : w ∈ Board (k*(m+1)-1) (l*(n+1)-1) :=
      inBoard.mpr ⟨⟨by omega,h1.trans (axis_lift hk y1).2⟩,⟨by omega,h2.trans (axis_lift hl y2).2⟩⟩
    exact Finset.mem_filter.mpr ⟨wb,Scale k l y,Finset.mem_image_of_mem _ hy,h1,h2⟩

theorem up_tiles {m n k l : Nat} (hk : 0 < k) (hl : 0 < l)
    {s : Finset Pt} (hs : s ⊆ Board m n) :
    Up (Board (k*(m+1)-1) (l*(n+1)-1)) (s.image (Scale k l)) = tileUp k l (Up (Board m n) s) := by
  classical
  ext w
  rw [mem_tileUp]
  constructor
  · intro hw
    obtain ⟨wb,v,hv,hvw⟩ := Finset.mem_filter.mp hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h1,h2⟩ := inBoard.mp wb
    obtain ⟨y1,y2⟩ := inBoard.mp (hs hy)
    obtain ⟨a,ha,ha'⟩ := floor_cell hk hvw.1 h1.2
    obtain ⟨b,hb,hb'⟩ := floor_cell hl hvw.2 h2.2
    have hab : (a,b) ∈ Board m n := inBoard.mpr ⟨⟨y1.1.trans ha.1,ha.2⟩,⟨y2.1.trans hb.1,hb.2⟩⟩
    have hp : (a,b) ∈ Up (Board m n) s := Finset.mem_filter.mpr ⟨hab,y,hy,ha.1,hb.1⟩
    exact ⟨(a,b),hp,ha'.1,ha'.2,hb'.1,hb'.2⟩
  · rintro ⟨p,hp,hpa,hpb,hpc,hpd⟩
    obtain ⟨bp,y,hy,hyp⟩ := Finset.mem_filter.mp hp
    obtain ⟨p1,p2⟩ := inBoard.mp bp
    obtain ⟨y1,y2⟩ := inBoard.mp (hs hy)
    have h1 := (Nat.mul_le_mul_left k hyp.1).trans hpa
    have h2 := (Nat.mul_le_mul_left l hyp.2).trans hpc
    have t1 : w.1 < k*(m+1) := hpb.trans_le (Nat.mul_le_mul_left k (Nat.succ_le_succ p1.2))
    have t2 : w.2 < l*(n+1) := hpd.trans_le (Nat.mul_le_mul_left l (Nat.succ_le_succ p2.2))
    have wb : w ∈ Board (k*(m+1)-1) (l*(n+1)-1) := inBoard.mpr
      ⟨⟨(axis_lift hk y1).1.trans h1,by omega⟩,⟨(axis_lift hl y2).1.trans h2,by omega⟩⟩
    exact Finset.mem_filter.mpr ⟨wb,Scale k l y,Finset.mem_image_of_mem _ hy,h1,h2⟩

theorem scaled_below {k l : Nat} (hk : 0 < k) (hl : 0 < l) {a b : Pt} :
    Below (Scale k l a) (Scale k l b) ↔ Below a b := by
  change (k*a.1 ≤ k*b.1 ∧ l*a.2 ≤ l*b.2) ↔ (a.1 ≤ b.1 ∧ a.2 ≤ b.2)
  constructor
  · rintro ⟨h,g⟩; exact ⟨le_of_mul_le_mul_left h hk,le_of_mul_le_mul_left g hl⟩
  · rintro ⟨h,g⟩; exact ⟨Nat.mul_le_mul_left k h,Nat.mul_le_mul_left l g⟩

theorem dilation {m n k l : Nat} (hk : 0 < k) (hl : 0 < l) {Y N : Finset Pt}
    (hy : Y ⊆ Board m n) (hn : N ⊆ Board m n) :
    ((∃ I, Fits (Board m n) Y N I) ↔ ∃ J, Fits (Board (k*(m+1)-1) (l*(n+1)-1))
      (Y.image (Scale k l)) (N.image (Scale k l)) J) ∧
    ((∃ I, Fits (Board m n) Y N I) →
      Unsure (Board (k*(m+1)-1) (l*(n+1)-1)) (Y.image (Scale k l)) (N.image (Scale k l)) + k*l*(m*n) =
        (k*(m+1)-1)*(l*(n+1)-1) + k*l*Unsure (Board m n) Y N) := by
  classical
  have hy' := scaled_subset hk hl hy
  have hn' := scaled_subset hk hl hn
  have feasible : (∃ I, Fits (Board m n) Y N I) ↔ ∃ J, Fits (Board (k*(m+1)-1) (l*(n+1)-1)) (Y.image (Scale k l)) (N.image (Scale k l)) J := by
    rw [fits_exists_iff hy hn, fits_exists_iff hy' hn']
    constructor
    · intro h z hz y hY hle
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hY
      exact h a ha b hb ((scaled_below hk hl).mp hle)
    · intro h z hz y hY hle
      exact h _ (Finset.mem_image_of_mem _ hz) _ (Finset.mem_image_of_mem _ hY) ((scaled_below hk hl).mpr hle)
  refine ⟨feasible,?_⟩
  intro h
  have sm := unsure_card hy hn h
  have big := unsure_card hy' hn' (feasible.mp h)
  have hpos : ∀ p ∈ Down (Board m n) Y, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    intro p hp
    have hb : p ∈ Board m n := (Finset.mem_filter.mp hp).1
    exact ⟨(inBoard.mp hb).1.1,(inBoard.mp hb).2.1⟩
  rw [down_tiles hk hl hy, up_tiles hk hl hn, tileDown_card hk hl hpos, tileUp_card k l _, boardCard] at big
  rw [boardCard] at sm
  have scaled := congrArg (fun c : Nat => k*l*c) sm
  simp only [Nat.mul_add] at scaled
  omega

end PEqualNP.Outside.L_lib_2453

theorem PEqualNP.Outside.L_lib_2453 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let X := Nat × Nat
let le := fun (u v : X) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
let grid := fun (m n : Nat) => (Finset.Icc 1 m) ×ˢ (Finset.Icc 1 n)
let fits := fun (board yes no I : Finset X) =>
  I ⊆ board ∧ yes ⊆ I ∧ Disjoint no I ∧
    ∀ x ∈ board, ∀ y ∈ I, le x y → x ∈ I
let unsure := fun (board yes no : Finset X) =>
  (board.filter (fun x => ∃ I J : Finset X,
    fits board yes no I ∧ fits board yes no J ∧ x ∈ I ∧ x ∉ J)).card
∀ m n k l : Nat, 0 < m → 0 < n → 0 < k → 0 < l →
  let small := grid m n
  let M := k*(m+1)-1
  let N := l*(n+1)-1
  let big := grid M N
  let lift := fun p : X => (k*p.1,l*p.2)
  ∀ yes no : Finset X, yes ⊆ small → no ⊆ small →
    ((∃ I, fits small yes no I) ↔ ∃ J, fits big (yes.image lift) (no.image lift) J) ∧
    ((∃ I, fits small yes no I) →
      unsure big (yes.image lift) (no.image lift) + k*l*(m*n) =
        M*N+k*l*(unsure small yes no))) := by
  classical
  exact fun m n k l _ _ hk hl Y N hY hN => by
    have de : (fun a b : Nat × Nat => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Nat × Nat)) := Subsingleton.elim _ _
    first
    | simpa only [de] using (@PEqualNP.Outside.L_lib_2453.dilation m n k l hk hl Y N hY hN)
    | rw [de]; exact @PEqualNP.Outside.L_lib_2453.dilation m n k l hk hl Y N hY hN
