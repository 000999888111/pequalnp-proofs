import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2846_aux

open Finset

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]
  [DecidableEq V] [DecidableEq I] [DecidableEq J]

def uniform (p : V → I) (Z : Finset V) : Prop :=
  ∀ x y, p x = p y → (x ∈ Z ↔ y ∈ Z)

def split (p : V → I) (S : Finset V) (i : I) : Prop :=
  (∃ x ∈ S, p x = i) ∧ ∃ y ∉ S, p y = i

noncomputable def mixed (p : V → I) (S : Finset V) : Finset I := by
  classical
  exact univ.filter (fun i => split p S i)

def cut (t : V → ℕ) (j : ℕ) : Finset V := univ.filter (fun x => t x < j)

omit [DecidableEq V] in
theorem atCut (t : V → ℕ) (j : ℕ) (x : V) : x ∈ cut t j ↔ t x < j := by
  simp [cut]

def word (p : V → I) (A : Finset I) (S : Finset V) := S.filter (fun x => p x ∈ A)

noncomputable def response (p : V → I) (q : V → J) (S X : Finset V) := by
  classical
  exact (univ \ S : Finset V).powerset.filter (fun Y => uniform p (X ∪ Y) ∨ uniform q (X ∪ Y))

noncomputable def family (p : V → I) (q : V → J) (S : Finset V) :=
  S.powerset.image (fun X => response p q S X)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem family_comm (p : V → I) (q : V → J) (S : Finset V) : family p q S = family q p S := by
  classical
  unfold family
  congr 1
  funext X
  unfold response
  exact filter_congr (fun _ _ => or_comm)

omit [Fintype I] in
theorem word_ok (p : V → I) (A : Finset I) (S : Finset V) :
    uniform p (word p A S ∪ word p A (univ \ S)) := by
  intro x y h
  simp [word, h]
  tauto

omit [Fintype J] [DecidableEq J] in
theorem lower (p : V → I) (q : V → J) (pair : I → J → V)
    (hp : ∀ i j, p (pair i j) = i) (hq : ∀ i j, q (pair i j) = j)
    (j₀ : J) (S : Finset V) (hs : ∀ i, split p S i) :
    2 ^ Fintype.card I ≤ (family p q S).card + 1 := by
  classical
  let mask := univ.filter (fun i => pair i j₀ ∈ S)
  let encode := fun A : Finset I => response p q S (word p A S)
  let pool : Finset (Finset I) := univ.erase mask
  have memCross (A B : Finset I) (x : V) :
      x ∈ word p A S ∪ word p B (univ \ S) ↔ if x ∈ S then p x ∈ A else p x ∈ B := by
    by_cases h : x ∈ S <;> simp [word, h]
  have cross (A B : Finset I) (e : encode A = encode B) :
      uniform p (word p A S ∪ word p B (univ \ S)) ∨
      uniform q (word p A S ∪ word p B (univ \ S)) := by
    let Y := word p B (univ \ S)
    have hy : Y ∈ encode B := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), Or.inl (word_ok p B S)⟩
    rw [← e] at hy
    exact (mem_filter.mp hy).2
  have inj : Set.InjOn encode pool := by
    intro A ha B hb e
    by_contra ne
    rcases cross A B e with row | col
    · apply ne
      ext i
      obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := hs i
      simpa only [memCross, ite_eq_left hx, ite_eq_right hy, ex, ey] using row x y (ex.trans ey.symm)
    · have opp (i : I) : i ∈ A ↔ i ∉ B := by
        by_contra! no
        have same : i ∈ A ↔ i ∈ B := by tauto
        have pin (x : V) : x ∈ word p A S ∪ word p B (univ \ S) ↔ i ∈ A := by
          rw [col x (pair i (q x)) (hq i (q x)).symm, memCross, hp]
          split <;> tauto
        apply ne
        ext k
        obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := hs k
        simpa only [memCross, ite_eq_left hx, ite_eq_right hy, ex, ey] using (pin x).trans (pin y).symm
      have aMem : A ≠ mask := (mem_erase.mp ha).1
      have bMem : B ≠ mask := (mem_erase.mp hb).1
      by_cases hit : ∃ i, pair i j₀ ∈ word p A S ∪ word p B (univ \ S)
      · obtain ⟨i,hi⟩ := hit
        apply aMem
        ext k
        have H := (col (pair i j₀) (pair k j₀) (by simp [hq])).mp hi
        rw [memCross, hp] at H
        simp only [mask, mem_filter, mem_univ, true_and]
        by_cases hk : pair k j₀ ∈ S <;> simp [hk] at H ⊢ <;> have := opp k <;> tauto
      · apply bMem
        ext k
        have H : pair k j₀ ∉ word p A S ∪ word p B (univ \ S) := fun h => hit ⟨k,h⟩
        rw [memCross, hp] at H
        simp only [mask, mem_filter, mem_univ, true_and]
        by_cases hk : pair k j₀ ∈ S <;> simp [hk] at H ⊢ <;> have := opp k <;> tauto
  have sub : pool.image encode ⊆ family p q S := by
    intro z hz
    obtain ⟨A,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,mem_powerset.mpr (filter_subset _ _),rfl⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have count := card_erase_add_one (mem_univ mask)
  simp only [card_univ, Fintype.card_finset] at count
  change (univ.erase mask).card ≤ _ at bound
  omega

def within (p : V → I) (S X : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, p x = p y → (x ∈ X ↔ y ∈ X)

omit [Fintype I] [DecidableEq I] in
theorem pieces (p : V → I) (S X Y : Finset V) (hx : X ⊆ S) (hy : Y ⊆ univ \ S) :
    uniform p (X ∪ Y) ↔ within p S X ∧ within p (univ \ S) Y ∧
      ∀ x ∈ S, ∀ y ∉ S, p x = p y → (x ∈ X ↔ y ∈ Y) := by
  classical
  have left (x : V) (h : x ∈ S) : x ∈ X ∪ Y ↔ x ∈ X := by
    have n : x ∉ Y := fun h' => (mem_sdiff.mp (hy h')).2 h
    simp [n]
  have right (x : V) (h : x ∉ S) : x ∈ X ∪ Y ↔ x ∈ Y := by
    have n : x ∉ X := fun h' => h (hx h')
    simp [n]
  have tail (x : V) : x ∈ univ \ S ↔ x ∉ S := by simp
  constructor
  · intro H
    exact ⟨fun x a y b e => (left x a).symm.trans ((H x y e).trans (left y b)),
      fun x a y b e => (right x ((tail x).mp a)).symm.trans ((H x y e).trans (right y ((tail y).mp b))),
      fun x a y b e => (left x a).symm.trans ((H x y e).trans (right y b))⟩
  · rintro ⟨l,r,c⟩ x y e
    by_cases a : x ∈ S <;> by_cases b : y ∈ S
    · exact (left x a).trans ((l x a y b e).trans (left y b).symm)
    · exact (left x a).trans ((c x a y b e).trans (right y b).symm)
    · exact (right x a).trans ((c y b x a e.symm).symm.trans (left y b).symm)
    · exact (right x a).trans ((r x ((tail x).mpr a) y ((tail y).mpr b) e).trans (right y b).symm)

omit [Fintype J] in
theorem upper (p : V → I) (q : V → J) (S : Finset V) (k : J)
    (one : ∀ j, split q S j → j = k) :
    (family p q S).card ≤ 2 ^ Fintype.card I + 3 := by
  classical
  let tail : Finset V := univ \ S
  let rows := (univ : Finset (Finset I)).image (fun A => response p q S (word p A S))
  let side := fun (b : Bool) => tail.powerset.filter (fun Y => within q tail Y ∧
    ∀ x ∈ S, ∀ y ∉ S, q x = q y → ((b = true) ↔ y ∈ Y))
  let cols := (univ : Finset Bool).image side
  have sub : family p q S ⊆ rows ∪ insert ∅ cols := by
    intro R hR
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hR
    have hx := mem_powerset.mp hX
    by_cases row : within p S X
    · apply mem_union_left
      let A := X.image p
      have eq : word p A S = X := by
        ext x
        simp only [word, mem_filter, A, mem_image]
        constructor
        · rintro ⟨hs,y,hy,e⟩
          exact (row y (hx hy) x hs e).mp hy
        · intro h
          exact ⟨hx h,x,h,rfl⟩
      exact mem_image.mpr ⟨A,mem_univ _,by rw [eq]⟩
    · apply mem_union_right
      by_cases col : within q S X
      · apply mem_insert_of_mem
        let b := decide (∃ x ∈ X, q x = k)
        have bit (x : V) (a : x ∈ S) (e : q x = k) : b = true ↔ x ∈ X := by
          simp only [b, decide_eq_true_eq]
          exact ⟨fun ⟨z,hz,ez⟩ => (col z (hx hz) x a (ez.trans e.symm)).mp hz,fun h => ⟨x,h,e⟩⟩
        refine mem_image.mpr ⟨b,mem_univ _,?_⟩
        apply filter_congr
        intro Y hY
        have hy := mem_powerset.mp hY
        rw [pieces p S X Y hx hy, pieces q S X Y hx hy]
        simp only [row,col,false_and,true_and,false_or]
        apply and_congr_right
        intro _
        have coord (x y : V) (a : x ∈ S) (d : y ∉ S) (e : q x = q y) : q x = k :=
          one _ ⟨⟨x,a,rfl⟩,y,d,e.symm⟩
        exact ⟨fun H x a y d e => (bit x a (coord x y a d e)).symm.trans (H x a y d e),
          fun H x a y d e => (bit x a (coord x y a d e)).trans (H x a y d e)⟩
      · apply mem_insert.mpr
        left
        apply eq_empty_iff_forall_notMem.mpr
        intro Y h
        obtain ⟨hy,hp | hq⟩ := mem_filter.mp h
        · exact row ((pieces p S X Y hx (mem_powerset.mp hy)).mp hp).1
        · exact col ((pieces q S X Y hx (mem_powerset.mp hy)).mp hq).1
  have hr : rows.card ≤ 2 ^ Fintype.card I := card_image_le.trans (by simp)
  have hc : cols.card ≤ 2 := card_image_le.trans (by simp)
  have hi := card_insert_le (∅ : Finset (Finset V)) cols
  have hu := card_union_le rows (insert ∅ cols)
  have hh := card_le_card sub
  omega

theorem forced {r c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (t : Fin r × Fin c → ℕ) (inj : Function.Injective t) :
    ∃ n, (∀ i, split Prod.fst (cut t n) i) ∨ (∀ j, split Prod.snd (cut t n) j) := by
  classical
  let a₀ : Fin r := ⟨0,by omega⟩
  let b₀ : Fin c := ⟨0,by omega⟩
  let P := fun n => ∃ i, ∀ j, t (i,j) < n
  have ex : ∃ n, P n := by
    refine ⟨(univ : Finset (Fin r × Fin c)).sup t + 1,a₀,fun j => ?_⟩
    exact Nat.lt_succ_of_le (le_sup (f := t) (mem_univ (a₀,j)))
  let n := Nat.find ex - 1
  obtain ⟨a,full⟩ := Nat.find_spec ex
  have he : Nat.find ex = n+1 := by have := full b₀; dsimp [n]; omega
  have pre : ¬ P n := Nat.find_min ex (by omega)
  by_cases touch : ∀ i, ∃ j, t (i,j) < n
  · refine ⟨n, Or.inl (fun i => ?_)⟩
    obtain ⟨j,hj⟩ := touch i
    have miss : ¬ ∀ k, t (i,k) < n := fun h => pre ⟨i,h⟩
    push Not at miss
    obtain ⟨k,hk⟩ := miss
    exact ⟨⟨(i,j),(atCut _ _ _).mpr hj,rfl⟩,(i,k),fun h => (Nat.not_lt_of_ge hk) ((atCut _ _ _).mp h),rfl⟩
  · push Not at touch
    obtain ⟨b,empty⟩ := touch
    have miss : ¬ ∀ k, t (a,k) < n := fun h => pre ⟨a,h⟩
    push Not at miss
    obtain ⟨k,hk⟩ := miss
    have key : t (a,k) = n := by have := full k; omega
    let _ := Fin.nontrivial_iff_two_le.mpr hc
    obtain ⟨l,hl⟩ := exists_ne k
    have diff : t (a,l) ≠ t (a,k) := fun e => hl (congrArg Prod.snd (inj e))
    have ab : b ≠ a := by
      rintro rfl
      have := empty l
      have := full l
      omega
    refine ⟨Nat.find ex, Or.inr (fun j => ?_)⟩
    have out : ¬ t (b,j) < Nat.find ex := by
      intro h
      have h' := empty j
      have eq : t (b,j) = t (a,k) := by omega
      exact ab (congrArg Prod.fst (inj eq))
    exact ⟨⟨(a,j),(atCut _ _ _).mpr (full j),rfl⟩,(b,j),fun h => out ((atCut _ _ _).mp h),rfl⟩

def scan {a b : ℕ} (p : V → Fin a) (q : V → Fin b) (x : V) : ℕ :=
  (finProdFinEquiv (q x,p x)).val

omit [Fintype V] [DecidableEq V] in
theorem scan_inj {a b : ℕ} (p : V → Fin a) (q : V → Fin b)
    (both : Function.Injective (fun x => (q x,p x))) : Function.Injective (scan p q) :=
  Fin.val_injective.comp (finProdFinEquiv.injective.comp both)

omit [Fintype V] [DecidableEq V] in
theorem scan_lt {a b : ℕ} (p : V → Fin a) (q : V → Fin b) {x y : V}
    (h : q x < q y) : scan p q x < scan p q y := by
  change (p x).val + a * (q x).val < (p y).val + a * (q y).val
  have e := Nat.mul_le_mul_left a (show (q x).val+1 ≤ (q y).val from h)
  rw [Nat.mul_succ] at e
  have := (p x).isLt
  omega

omit [DecidableEq V] in
theorem scan_unique {a b : ℕ} (p : V → Fin a) (q : V → Fin b) (n : ℕ)
    {i j : Fin b} (hi : split q (cut (scan p q) n) i) (hj : split q (cut (scan p q) n) j) :
    i = j := by
  have no (i j : Fin b) (hi : split q (cut (scan p q) n) i)
      (hj : split q (cut (scan p q) n) j) : ¬ i < j := by
    intro lt
    obtain ⟨_,x,hx,eqx⟩ := hi
    obtain ⟨⟨y,hy,eqy⟩,_⟩ := hj
    have h := scan_lt p q (x := x) (y := y) (by simpa only [eqx,eqy] using lt)
    exact hx ((atCut _ _ _).mpr (h.trans ((atCut _ _ _).mp hy)))
  exact le_antisymm (le_of_not_gt (no j i hj hi)) (le_of_not_gt (no i j hi hj))

omit [DecidableEq V] in
theorem scan_bound {a b : ℕ} (p : V → Fin a) (q : V → Fin b) (n : ℕ) :
    (mixed q (cut (scan p q) n)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  exact scan_unique p q n (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem scan_states {a b : ℕ} (p : V → Fin a) (q : V → Fin b) (n : ℕ) (j₀ : Fin b) :
    (family p q (cut (scan p q) n)).card ≤ 2^a + 3 := by
  classical
  let S := cut (scan p q) n
  obtain ⟨k,hk⟩ : ∃ k, ∀ j, split q S j → j = k := by
    by_cases h : ∃ j, split q S j
    · obtain ⟨k,h⟩ := h
      exact ⟨k,fun _ h' => scan_unique p q n h' h⟩
    · exact ⟨j₀,fun j hj => False.elim (h ⟨j,hj⟩)⟩
  simpa only [Fintype.card_fin] using upper p q S k hk

theorem fst_split {r c : ℕ} (S : Finset (Fin r × Fin c)) (i : Fin r) :
    split Prod.fst S i ↔ (∃ j, (i,j) ∈ S) ∧ ∃ j, (i,j) ∉ S := by
  constructor
  · rintro ⟨⟨⟨_,j⟩,hj,rfl⟩,⟨a,k⟩,hk,e⟩
    change a = _ at e
    subst a
    exact ⟨⟨j,hj⟩,k,hk⟩
  · rintro ⟨⟨j,hj⟩,k,hk⟩
    exact ⟨⟨(_,j),hj,rfl⟩,(_,k),hk,rfl⟩

theorem snd_split {r c : ℕ} (S : Finset (Fin r × Fin c)) (j : Fin c) :
    split Prod.snd S j ↔ (∃ i, (i,j) ∈ S) ∧ ∃ i, (i,j) ∉ S := by
  constructor
  · rintro ⟨⟨⟨i,_⟩,hi,rfl⟩,⟨k,b⟩,hk,e⟩
    change b = _ at e
    subst b
    exact ⟨⟨i,hi⟩,k,hk⟩
  · rintro ⟨⟨i,hi⟩,k,hk⟩
    exact ⟨⟨(i,_),hi,rfl⟩,(k,_),hk,rfl⟩

theorem fst_uniform {r c : ℕ} (Z : Finset (Fin r × Fin c)) :
    uniform Prod.fst Z ↔ ∀ i j k, ((i,j) ∈ Z ↔ (i,k) ∈ Z) := by
  constructor
  · exact fun h i j k => h (i,j) (i,k) rfl
  · rintro h ⟨i,j⟩ ⟨l,k⟩ (e : i = l)
    subst l
    exact h i j k

theorem snd_uniform {r c : ℕ} (Z : Finset (Fin r × Fin c)) :
    uniform Prod.snd Z ↔ ∀ i j k, ((j,i) ∈ Z ↔ (k,i) ∈ Z) := by
  constructor
  · exact fun h i j k => h (j,i) (k,i) rfl
  · rintro h ⟨j,i⟩ ⟨k,l⟩ (e : i = l)
    subst l
    exact h i j k

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem all_card (p : V → I) (S : Finset V) (h : ∀ i, split p S i) :
    (mixed p S).card = Fintype.card I := by
  classical
  simp [mixed,h]

theorem main (r c : ℕ) (hr : 2 ≤ r) (hc : 2 ≤ c) :
    let p := @Prod.fst (Fin r) (Fin c)
    let q := @Prod.snd (Fin r) (Fin c)
    (∀ a b : ℕ, 0 < a → 0 < b →
      ((∃ t : Fin r × Fin c → ℕ, Function.Injective t ∧ ∀ j,
        (mixed p (cut t j)).card ≤ a ∧ (mixed q (cut t j)).card ≤ b) ↔ r ≤ a ∨ c ≤ b)) ∧
    (∃ t : Fin r × Fin c → ℕ, Function.Injective t ∧ ∀ j,
      (family p q (cut t j)).card ≤ 2^(min r c)+3) ∧
    (∀ t : Fin r × Fin c → ℕ, Function.Injective t → ∃ j,
      2^(min r c) ≤ (family p q (cut t j)).card + 1) := by
  classical
  let p := @Prod.fst (Fin r) (Fin c)
  let q := @Prod.snd (Fin r) (Fin c)
  let i₀ : Fin r := ⟨0,by omega⟩
  let j₀ : Fin c := ⟨0,by omega⟩
  have colInj : Function.Injective (scan p q) :=
    scan_inj p q (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have rowInj : Function.Injective (scan q p) :=
    scan_inj q p (fun _ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine ⟨?_,?_,?_⟩
  · intro a b ha hb
    constructor
    · rintro ⟨t,inj,H⟩
      obtain ⟨n,L | R⟩ := forced hr hc t inj
      · left
        simpa only [all_card _ _ L,Fintype.card_fin] using (H n).1
      · right
        simpa only [all_card _ _ R,Fintype.card_fin] using (H n).2
    · rintro (h | h)
      · exact ⟨scan p q,colInj,fun n => ⟨(card_le_univ _).trans (by simpa using h),
          (scan_bound p q n).trans hb⟩⟩
      · exact ⟨scan q p,rowInj,fun n => ⟨(scan_bound q p n).trans ha,
          (card_le_univ _).trans (by simpa using h)⟩⟩
  · by_cases h : r ≤ c
    · exact ⟨scan p q,colInj,fun n => by simpa only [min_eq_left h] using scan_states p q n j₀⟩
    · refine ⟨scan q p,rowInj,fun n => ?_⟩
      rw [family_comm, min_eq_right (by omega)]
      exact scan_states q p n i₀
  · intro t inj
    obtain ⟨n,L | R⟩ := forced hr hc t inj
    · refine ⟨n,le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left r c)) ?_⟩
      simpa only [Fintype.card_fin] using
        lower p q Prod.mk (fun _ _ => rfl) (fun _ _ => rfl) j₀ (cut t n) L
    · refine ⟨n,le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right r c)) ?_⟩
      rw [family_comm]
      simpa only [Fintype.card_fin] using
        lower q p (fun j i => (i,j)) (fun _ _ => rfl) (fun _ _ => rfl) i₀ (cut t n) R

end PEqualNP.Outside.L_lib_2846_aux

open PEqualNP.Outside.L_lib_2846_aux in
theorem PEqualNP.Outside.L_lib_2846 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ r c : Nat, 2 ≤ r → 2 ≤ c →
    let V := Fin r × Fin c
    let ok := fun Z : Finset V =>
      (∀ i j k, ((i,j) ∈ Z ↔ (i,k) ∈ Z)) ∨
      (∀ i j k, ((j,i) ∈ Z ↔ (k,i) ∈ Z))
    let rows := fun S : Finset V =>
      ((Finset.univ : Finset (Fin r)).filter (fun i =>
        (∃ j, (i,j) ∈ S) ∧ ∃ j : Fin c, (i,j) ∉ S)).card
    let cols := fun S : Finset V =>
      ((Finset.univ : Finset (Fin c)).filter (fun j =>
        (∃ i, (i,j) ∈ S) ∧ ∃ i : Fin r, (i,j) ∉ S)).card
    let before := fun (t : V → Nat) (j : Nat) =>
      (Finset.univ : Finset V).filter (fun x => t x < j)
    let states := fun (S : Finset V) =>
      (S.powerset.image (fun X =>
        (Finset.univ \ S : Finset V).powerset.filter (fun Y => ok (X ∪ Y)))).card
    (∀ a b : Nat, 0 < a → 0 < b →
      ((∃ t : V → Nat, Function.Injective t ∧ ∀ j,
        rows (before t j) ≤ a ∧ cols (before t j) ≤ b) ↔
      r ≤ a ∨ c ≤ b)) ∧
    (∃ t : V → Nat, Function.Injective t ∧ ∀ j,
      states (before t j) ≤ 2^(min r c)+3) ∧
    (∀ t : V → Nat, Function.Injective t → ∃ j,
      2^(min r c) ≤ states (before t j)+1)) := by
  classical
  intro r c hr hc V ok rows cols before states
  have b (t : V → ℕ) (j : ℕ) : before t j = cut t j := by
    ext x
    simp [before, cut]
  have R (S : Finset V) : rows S = (mixed Prod.fst S).card := by
    apply congrArg Finset.card
    ext i
    simp [mixed, fst_split]
  have C (S : Finset V) : cols S = (mixed Prod.snd S).card := by
    apply congrArg Finset.card
    ext j
    simp [mixed, snd_split]
  have w (S : Finset V) : states S = (family Prod.fst Prod.snd S).card := by
    apply congrArg Finset.card
    ext Z
    simp only [family, Finset.mem_image]
    congr! 3 with X
    refine (congrArg (fun A : Finset (Finset V) => A = Z) ?_).to_iff
    ext Y
    simp [response, fst_uniform, snd_uniform, ok]
    intro _
    constructor <;> intro h x hx <;> simpa only [Finset.mem_sdiff] using h hx
  simp only [b, R, C, w]
  exact main r c hr hc

