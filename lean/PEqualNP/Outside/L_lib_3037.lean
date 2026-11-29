import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.Outside.L_lib_3037
open Finset

private abbrev edges (n : Nat) := Finset (Fin n × Fin n)
private noncomputable def front {n : Nat} (E : edges n) (m : Nat) : Finset (Fin n) := by
  classical
  exact univ.filter (fun u => u.val < m ∧ ∃ v : Fin n, (u,v) ∈ E ∧ m ≤ v.val)
private def allowed {n : Nat} (w : Nat) (E : edges n) : Prop :=
  (∀ e ∈ E, e.1 < e.2) ∧ (∃ L : Finset (Fin n), ∀ e ∈ E, e.1 ∈ L ↔ e.2 ∉ L) ∧
  ∀ m : Nat, m ≤ n → (front E m).card ≤ w
private noncomputable def feasible {n : Nat} (h : Nat) (E : edges n) (B : Nat) : Prop := by
  classical
  exact ∃ M : Fin (2*h) → Finset (Fin n),
    (∀ i, (M i).card ≤ B ∧ ∀ e ∈ E, e.1 ∈ M i ∨ e.2 ∈ M i) ∧
    ∀ v : Fin n, h ≤ (univ.filter (fun i => v ∈ M i)).card
private noncomputable def rect (n a : Nat) : edges n := by
  classical
  exact univ.filter (fun e => e.1.val < a ∧ a ≤ e.2.val)
private def price (n w : Nat) := min ((n+w+1)/2) ((2*n+1)/3)


private def indep {n : Nat} (E : edges n) (X : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, e.1 ∈ X → e.2 ∉ X

private lemma pair_menu {n h B : Nat} {E : edges n} {X Y : Finset (Fin n)}
    (xi : indep E X) (yi : indep E Y) (xy : Disjoint X Y)
    (xc : n-X.card ≤ B) (yc : n-Y.card ≤ B) : feasible h E B := by
  classical
  let M (i : Fin (2*h)) : Finset (Fin n) := if i.val < h then Xᶜ else Yᶜ
  refine ⟨M, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < h
    · refine ⟨by simpa only [M,ite_eq_left hi,card_compl,Fintype.card_fin] using xc, ?_⟩
      intro e he
      simpa [M,hi] using (show e.1 ∉ X ∨ e.2 ∉ X from or_iff_not_imp_left.mpr (fun hx => xi e he (not_not.mp hx)))
    · refine ⟨by simpa only [M,ite_eq_right hi,card_compl,Fintype.card_fin] using yc, ?_⟩
      intro e he
      simpa [M,hi] using (show e.1 ∉ Y ∨ e.2 ∉ Y from or_iff_not_imp_left.mpr (fun hy => yi e he (not_not.mp hy)))
  · intro v
    apply (Finset.card_fin h).symm.le.trans
    by_cases hv : v ∈ X
    · let f (i : Fin h) : Fin (2*h) := ⟨i.val+h,by have := i.isLt; omega⟩
      apply card_le_card_of_injOn f
      · intro i _
        have hy := (Finset.disjoint_left.mp xy) hv
        have hs : ¬(f i).val < h := by dsimp [f]; omega
        simpa [M,hs] using hy
      · intro i _ j _ eq
        have he := congrArg Fin.val eq
        apply Fin.ext
        dsimp [f] at he
        omega
    · let f (i : Fin h) : Fin (2*h) := ⟨i.val,by have := i.isLt; omega⟩
      apply card_le_card_of_injOn f
      · intro i _
        have hs : (f i).val < h := i.isLt
        simpa [M,hs] using hv
      · intro i _ j _ eq
        exact Fin.ext (congrArg (fun z : Fin (2*h) => z.val) eq)

private lemma split_large {n h B : Nat} {E : edges n} {X : Finset (Fin n)}
    (xi : indep E X) (hx : 2*(n-B) ≤ X.card) : feasible h E B := by
  classical
  obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show n-B ≤ X.card by omega)
  have cz := card_sdiff_of_subset sub
  apply pair_menu (X:=Y) (Y:=X\Y)
  · intro e he h1 h2
    exact xi e he (sub h1) (sub h2)
  · intro e he h1 h2
    exact xi e he (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
  · exact disjoint_sdiff_self_right
  · omega
  · omega

private lemma upper_bip {n h w : Nat} {E : edges n} (ha : allowed w E) :
    feasible h E ((2*n+1)/3) := by
  classical
  obtain ⟨L,hl⟩ := ha.2.1
  have a : indep E L := fun e he => (hl e he).mp
  have b : indep E Lᶜ := by
    intro e he hx hy
    exact (mem_compl.mp hx) ((hl e he).mpr (mem_compl.mp hy))
  have c := L.card_add_card_compl
  simp only [Fintype.card_fin] at c
  by_cases h1 : n-L.card ≤ (2*n+1)/3
  · by_cases h2 : n-Lᶜ.card ≤ (2*n+1)/3
    · exact pair_menu a b disjoint_compl_right h1 h2
    · exact split_large a (by omega)
  · exact split_large b (by omega)

private noncomputable def side {n : Nat} (E : edges n) (L : Finset (Fin n)) (m : Nat) : Finset (Fin n) := by
  classical
  exact univ.filter (fun u => u ∉ front E m ∧ (u.val < m ↔ u ∈ L))

private lemma mem_side {n : Nat} {E : edges n} {L : Finset (Fin n)} {m : Nat} {u : Fin n} :
    u ∈ side E L m ↔ u ∉ front E m ∧ (u.val < m ↔ u ∈ L) := by classical simp [side]
private lemma mem_front {n : Nat} {E : edges n} {m : Nat} {u : Fin n} :
    u ∈ front E m ↔ u.val < m ∧ ∃ v : Fin n, (u,v) ∈ E ∧ m ≤ v.val := by classical simp [front]

private lemma side_indep {n : Nat} {E : edges n} {L : Finset (Fin n)}
    (orient : ∀ e ∈ E, e.1 < e.2) (color : ∀ e ∈ E, e.1 ∈ L ↔ e.2 ∉ L) (m : Nat) : indep E (side E L m) := by
  intro e he hx hy
  obtain ⟨fx,x⟩ := mem_side.mp hx
  obtain ⟨_,y⟩ := mem_side.mp hy
  have o : e.1.val < e.2.val := orient e he
  have col := color e he
  by_cases hl : e.1.val < m
  · have hr : ¬e.2.val < m := fun h => (col.mp (x.mp hl)) (y.mp h)
    exact fx (mem_front.mpr ⟨hl,e.2,he,by omega⟩)
  · have hr : ¬e.2.val < m := by omega
    exact hl (x.mpr (col.mpr (fun h => hr (y.mpr h))))

private lemma side_disjoint {n : Nat} (E : edges n) (L : Finset (Fin n)) (m : Nat) :
    Disjoint (side E L m) (side E Lᶜ m) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hx hy
  have a := (mem_side.mp hx).2
  have b := (mem_side.mp hy).2
  simp only [mem_compl] at b
  tauto

private lemma count_sides {n : Nat} (E : edges n) (L : Finset (Fin n)) (m : Nat) :
    (side E L m).card + (side E Lᶜ m).card + (front E m).card = n := by
  classical
  have eq : side E L m ∪ side E Lᶜ m = (front E m)ᶜ := by
    ext u
    simp only [mem_union,mem_side,mem_compl]
    tauto
  have hh := congrArg Finset.card eq
  rw [card_union_of_disjoint (side_disjoint E L m)] at hh
  have hc := (front E m).card_compl_add_card
  simp only [Fintype.card_fin] at hc
  omega

private lemma persists {n : Nat} (E : edges n) (L : Finset (Fin n)) {m : Nat} (hm : m < n) :
    (side E L m).erase ⟨m,hm⟩ ⊆ side E L (m+1) := by
  classical
  intro v hv
  obtain ⟨hne,hold⟩ := mem_erase.mp hv
  obtain ⟨safe,col⟩ := mem_side.mp hold
  have neq : v.val ≠ m := fun e => hne (Fin.ext e)
  refine mem_side.mpr ⟨?_,?_⟩
  · intro bad
    obtain ⟨q,t,ht,lt⟩ := mem_front.mp bad
    exact safe (mem_front.mpr ⟨by omega,t,ht,by omega⟩)
  · exact (show v.val < m+1 ↔ v.val < m by omega).trans col

private lemma crosses {n t : Nat} (x y : Nat → Nat)
    (total : ∀ m, m ≤ n → 2*t ≤ x m + y m)
    (nx : ∀ m, m < n → x m ≤ x (m+1)+1)
    (ny : ∀ m, m < n → y m ≤ y (m+1)+1)
    (xy : x 0 = y n) (yx : y 0 = x n) :
    ∃ m, m ≤ n ∧ t ≤ x m ∧ t ≤ y m := by
  by_contra fail
  have carry (a b : Nat → Nat) (ab : ∀ m, m ≤ n → 2*t ≤ a m + b m)
      (nb : ∀ m, m < n → b m ≤ b (m+1)+1)
      (bad : ∀ m, m ≤ n → t ≤ a m → t ≤ b m → False) (st : a 0 < t) : a n < t := by
    have go : ∀ j, j ≤ n → a j < t := by
      intro j
      induction j with
      | zero => exact fun _ => st
      | succ j ih =>
        intro hj
        have prev := ih (by omega)
        have sz := ab j (by omega)
        have nxt := nb j (by omega)
        by_contra hs
        exact bad (j+1) hj (by omega) (by omega)
    exact go n le_rfl
  have b1 : ∀ m, m ≤ n → t ≤ x m → t ≤ y m → False := fun m hm hx hy => fail ⟨m,hm,hx,hy⟩
  have sz := total n le_rfl
  by_cases h0 : x 0 < t
  · have last := carry x y total ny b1 h0
    omega
  · have low : y 0 < t := by
      by_contra h
      exact b1 0 (by omega) (by omega) (by omega)
    have last := carry y x (fun m hm => by have := total m hm; omega) nx (fun m hm hy hx => b1 m hm hx hy) low
    omega

private lemma end_side {n : Nat} (E : edges n) (L : Finset (Fin n)) : side E L n = side E Lᶜ 0 := by
  classical
  ext u
  have emptyN : u ∉ front E n := by
    intro hf
    obtain ⟨_,v,_,h⟩ := mem_front.mp hf
    exact (not_le_of_gt v.isLt) h
  have emptyZ : u ∉ front E 0 := fun z => Nat.not_lt_zero _ (mem_front.mp z).1
  simp [mem_side,emptyN,emptyZ,u.isLt]

private lemma upper_front {n w h : Nat} {E : edges n} (a : allowed w E) :
    feasible h E ((n+w+1)/2) := by
  classical
  obtain ⟨orient,⟨L,col⟩,width⟩ := a
  let size (L : Finset (Fin n)) (m : Nat) := (side E L m).card
  have loss (L : Finset (Fin n)) (m : Nat) (hm : m < n) : size L m ≤ size L (m+1)+1 := by
    have sub := card_le_card (persists E L hm)
    have er := (show (side E L m).card-1 ≤ ((side E L m).erase (⟨m,hm⟩ : Fin n)).card from pred_card_le_card_erase)
    dsimp [size]
    omega
  have tots (m : Nat) (hm : m ≤ n) : 2*(n-((n+w+1)/2)) ≤ size L m + size Lᶜ m := by
    have q := count_sides E L m
    have r := width m hm
    dsimp [size]
    omega
  obtain ⟨m,_,xl,yl⟩ := crosses (size L) (size Lᶜ) tots (loss L) (loss Lᶜ)
    (by simp only [size,end_side,compl_compl]) (by simp only [size,end_side])
  have c2 (e) (he : e ∈ E) : e.1 ∈ Lᶜ ↔ e.2 ∉ Lᶜ := by
    simp only [mem_compl,not_not]
    have := col e he
    tauto
  exact pair_menu (side_indep orient col m) (side_indep orient c2 m) (side_disjoint E L m)
    (by dsimp [size] at xl; omega) (by dsimp [size] at yl; omega)

private theorem universal {n w h : Nat} {E : edges n} (a : allowed w E) : feasible h E (price n w) := by
  unfold price
  rcases le_total ((n+w+1)/2) ((2*n+1)/3) with hl|hr
  · rw [min_eq_left hl]
    exact upper_front a
  · rw [min_eq_right hr]
    exact upper_bip a

private theorem rect_allowed (n w : Nat) : allowed w (rect n (min w (n/3))) := by
  classical
  let t := min w (n/3)
  have edge (e : Fin n × Fin n) (he : e ∈ rect n t) : e.1.val<t ∧ t≤e.2.val :=
    (Finset.mem_filter.mp he).2
  refine ⟨fun e he => (show e.1.val<e.2.val from Nat.lt_of_lt_of_le (edge e he).1 (edge e he).2),?_,?_⟩
  · refine ⟨Finset.univ.filter (fun i : Fin n => i.val<t),?_⟩
    intro e he
    simp [* , (edge e he).1, Nat.not_lt.mpr (edge e he).2]
  · intro m _
    apply le_trans (b := (Finset.range t).card)
    · apply Finset.card_le_card_of_injOn Fin.val
      · intro i hi
        obtain ⟨_,v,he,_⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (edge (i,v) he).1
      · exact fun _ _ _ _ eq => Fin.ext eq
    · simpa only [Finset.card_range] using min_le_left w (n/3)

private theorem normalizeFilter {α : Type*} (p : α → Prop) [d : DecidablePred p] (s : Finset α) :
    @Finset.filter α p d s = @Finset.filter α p (fun a => Classical.propDecidable (p a)) s := by
  rw [Subsingleton.elim d (fun a => Classical.propDecidable (p a))]

private theorem rect_lower {n w h B : Nat} (hh : 0 < h)
    (f : feasible h (rect n (min w (n/3))) B) : price n w ≤ B := by
  classical
  let a := min w (n/3)
  have an : a ≤ n := by dsimp [a]; omega
  let L := Finset.univ.image (Fin.castLE an)
  have lcard : L.card = a := by
    rw [show L.card = (Finset.univ : Finset (Fin a)).card from
      Finset.card_image_of_injective _ (Fin.castLE_injective an)]
    simp
  have contains (v : Fin n) : v∈L ↔ v.val < a := by
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact i.isLt
    · intro hv
      exact Finset.mem_image.mpr ⟨⟨v.val,hv⟩,Finset.mem_univ _,Fin.ext rfl⟩
  obtain ⟨M,covers,quota⟩ := f
  have rcard : Lᶜ.card = n-a := by simp [Finset.card_compl,lcard]
  by_cases full : ∃ i, Lᶜ ⊆ M i
  · obtain ⟨i,hi⟩ := full
    have lb := (Finset.card_le_card hi).trans (covers i).1
    rw [rcard] at lb
    unfold price
    dsimp [a] at lb
    omega
  · have left (i) : L ⊆ M i := by
      intro u hu
      obtain ⟨v,hr,hv⟩ := Finset.not_subset.mp (show ¬ Lᶜ ⊆ M i from fun t => full ⟨i,t⟩)
      have hedge : (u,v)∈rect n a := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,(contains u).mp hu,le_of_not_gt (fun lt => (Finset.mem_compl.mp hr) ((contains v).mpr lt))⟩
      exact ((covers i).2 _ hedge).resolve_right hv
    have bound (i) : ((M i) \ L).card ≤ B-a := by
      rw [Finset.card_sdiff_of_subset (left i),lcard]
      exact Nat.sub_le_sub_right (covers i).1 a
    have pairs : ∑ v ∈ Lᶜ, (Finset.univ.filter (fun i => v∈M i)).card =
        ∑ i, ((M i) \ L).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.card_filter]
      congr 1
      ext v
      simp [and_comm]
    have low : (n-a)*h ≤ ∑ v ∈ Lᶜ, (Finset.univ.filter (fun i => v∈M i)).card := by
      simpa [rcard] using (Finset.sum_le_sum (s:=Lᶜ) (f:=fun _ => h) (fun v _ => quota v))
    have high : (∑ i, ((M i) \ L).card) ≤ 2*h*(B-a) := by
      simpa using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => B-a) (fun i _ => bound i))
    rw [pairs] at low
    have coarse : n-a ≤ 2*(B-a) := by
      apply Nat.le_of_mul_le_mul_right (c:=h) _ hh
      simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using low.trans high
    have aB : a ≤ B := by
      let i : Fin (2*h) := ⟨0,by omega⟩
      simpa [lcard] using (Finset.card_le_card (left i)).trans (covers i).1
    dsimp [a] at coarse aB
    unfold price
    omega

end PEqualNP.Outside.L_lib_3037

open PEqualNP.Outside.L_lib_3037 in
theorem PEqualNP.Outside.L_lib_3037 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n w h : Nat, 0 < h →
  let V := Fin n
  let U := (Finset.univ : Finset V)
  let seeds := (Finset.univ : Finset (Fin (2*h)))
  let allowed := fun (E : Finset (V × V)) =>
    (∀ e ∈ E, e.1 < e.2) ∧
    (∃ L : Finset V, ∀ e ∈ E, e.1 ∈ L ↔ e.2 ∉ L) ∧
    ∀ m : Nat, m ≤ n →
      (U.filter (fun u => u.val < m ∧ ∃ v : V, (u,v) ∈ E ∧ m ≤ v.val)).card ≤ w
  let feasible := fun (E : Finset (V × V)) (B : Nat) =>
    ∃ M : Fin (2*h) → Finset V,
      (∀ i, (M i).card ≤ B ∧ ∀ e ∈ E, e.1 ∈ M i ∨ e.2 ∈ M i) ∧
      ∀ v : V, h ≤ (seeds.filter (fun i => v ∈ M i)).card
  let a := min w (n/3)
  let rect := (Finset.univ : Finset (V × V)).filter
    (fun e => e.1.val < a ∧ a ≤ e.2.val)
  let price := min ((n+w+1)/2) ((2*n+1)/3)
  IsLeast {B : Nat | ∀ E : Finset (V × V), allowed E → feasible E B} price ∧
    allowed rect ∧ IsLeast {B : Nat | feasible rect B} price := by
  intro n w h hh
  have ar := rect_allowed n w
  have claim : IsLeast {B : Nat | ∀ E : edges n, allowed w E → feasible h E B} (price n w) ∧
      allowed w (rect n (min w (n/3))) ∧
      IsLeast {B : Nat | feasible h (rect n (min w (n/3))) B} (price n w) := by
    refine ⟨⟨fun _ he => universal he,?_⟩,ar,⟨universal ar,?_⟩⟩
    · intro B hb
      exact rect_lower hh (hb _ ar)
    · intro B hb
      exact rect_lower hh hb
  simpa only [allowed,feasible,rect,front,price,normalizeFilter] using claim

