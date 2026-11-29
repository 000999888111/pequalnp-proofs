import PEqualNP.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_lib_2435
open Finset Function
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev Board (n : ℕ) := Finset (V n × V n)
abbrev Perm (n : ℕ) := Equiv.Perm (V n)
def Good (A : Board n) (p : Perm n) := ∀ i, (p i,i) ∈ A
def Rigid (A : Board n) := (∀ i, (i,i) ∈ A) ∧ ∀ p : Perm n, Good A p → p = 1
def Near (A : Board n) (i : V n) (p : Perm n) := ∀ j, j ≠ i → (p j,j) ∈ A
noncomputable def near (A : Board n) (i : V n) : Finset (Perm n) := by classical exact univ.filter (Near A i)
lemma memNear {A : Board n} {i} {p} : p ∈ near A i ↔ Near A i p := by classical simp [near]
lemma periodicFixed {A : Board n} (rig : Rigid A) (f : V n → V n) (ok : ∀ i, (f i,i) ∈ A) {i} (hi : i ∈ periodicPts f) : f i = i := by
  classical
  let S := periodicPts f
  have b := bijOn_periodicPts f
  let g (x : V n) := if x ∈ S then f x else x
  have inj : Injective g := by
    intro x y he
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [g,hx,hy] at he
    · exact b.injOn hx hy he
    · exact False.elim (hy (he ▸ b.mapsTo hx))
    · exact False.elim (hx (he ▸ b.mapsTo hy))
    · exact he
  let p := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp inj)
  have pg : Good A p := by
    intro x
    change (g x,x) ∈ A
    by_cases hx : x ∈ S <;> simp [g,hx,ok,rig.1]
  have eq := DFunLike.congr_fun (rig.2 p pg) i
  change g i = i at eq
  simpa [g,S,hi] using eq
lemma collisionPeriodic (f : V n → V n) (i : V n)
    (coll : ∀ x y, f x = f y → x = y ∨ f x = i) : i ∈ periodicPts f := by
  obtain ⟨a,b,h,ne⟩ : ∃ a b, f^[a] i = f^[b] i ∧ a ≠ b := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] i)
  have aux : ∀ a d : ℕ, 0 < d → f^[a] i = f^[a+d] i → i ∈ periodicPts f := by
    intro a
    induction a with
    | zero => intro d hd h; exact mk_mem_periodicPts hd (by change f^[d] i = i; simpa using h.symm)
    | succ a ih =>
      intro d hd h
      rw [show a+1+d = (a+d)+1 by omega,iterate_succ_apply',iterate_succ_apply'] at h
      rcases coll _ _ h with e|e
      · exact ih d hd e
      · exact mk_mem_periodicPts (Nat.succ_pos a) (by change f^[a+1] i = i; simpa [iterate_succ_apply'] using e)
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · exact aux a (b-a) (by omega) (by simpa [Nat.add_sub_of_le hlt.le] using h)
  · exact aux b (a-b) (by omega) (by simpa [Nat.add_sub_of_le hlt.le] using h.symm)
lemma forcedFix {A : Board n} (rig : Rigid A) {i j : V n} (ij : i ≠ j) (edge : (i,j) ∈ A) {p : Perm n} (hp : Near A j p) : p i = i := by
  classical
  let f (x : V n) := if x = j then i else p x
  have ok : ∀ x, (f x,x) ∈ A := by intro x; by_cases h : x=j <;> simp_all [f,Near]
  have coll : ∀ x y, f x = f y → x=y ∨ f x=i := by
    intro x y h
    by_cases hx : x=j <;> by_cases hy : y=j <;> simp_all [f]
  simpa [f,ij] using periodicFixed rig f ok (collisionPeriodic f i coll)
def nbr (A : Board n) (i : V n) := univ.filter (fun j => j ≠ i ∧ (i,j) ∈ A)
noncomputable def w (A : Board n) (i : V n) := (near A i).card
noncomputable def fiber (A : Board n) (i j : V n) := (near A i).filter (fun p => p.symm i = j)
lemma mf {A : Board n} {i j} {p} : p ∈ fiber A i j ↔ Near A i p ∧ p j = i := by
  classical
  simp only [fiber,mem_filter,memNear,Equiv.symm_apply_eq]
  tauto
lemma cardFiber {A : Board n} (rig : Rigid A) (i j : V n) :
    (fiber A i j).card = if j=i then 1 else if (i,j) ∈ A then w A j else 0 := by
  classical
  split_ifs with ji edge
  · subst j
    have H : fiber A i i = {1} := by
      ext p
      rw [mf,mem_singleton]
      constructor
      · rintro ⟨hp,pi⟩
        apply rig.2
        intro x
        by_cases h : x=i
        · simpa [h,pi] using rig.1 i
        · exact hp x h
      · rintro rfl; exact ⟨fun x _ => rig.1 x,rfl⟩
    simp [H]
  · let T (p : Perm n) := (Equiv.swap i j).trans p
    have invol : ∀ p, T (T p) = p := by intro p; ext x; simp [T]
    apply Finset.card_bij' (fun p _ => T p) (fun p _ => T p)
    · intro p h; obtain ⟨hp,hj⟩ := mf.mp h
      apply memNear.mpr; intro x hx
      by_cases xi : x=i
      · subst x; simpa [T,hj] using rig.1 i
      · simpa [T,Equiv.swap_apply_of_ne_of_ne xi hx] using hp x xi
    · intro p h; have hp := memNear.mp h
      have fixi := forcedFix rig (Ne.symm ji) edge hp
      apply mf.mpr; constructor
      · intro x hx
        by_cases xj : x=j
        · subst x; simpa [T,fixi] using edge
        · simpa [T,Equiv.swap_apply_of_ne_of_ne hx xj] using hp x xj
      · simp [T,fixi]
    · exact fun p _ => invol p
    · exact fun p _ => invol p
  · apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p h; obtain ⟨hp,hj⟩ := mf.mp h; have := hp j ji; simpa [hj,edge] using this
lemma recur {A : Board n} (rig : Rigid A) (i : V n) : w A i = 1 + ∑ j ∈ nbr A i, w A j := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s:=near A i) (t:=univ) (f:=fun p : Perm n => p.symm i) (fun _ _ => mem_univ _)
  change w A i = ∑ j, (fiber A i j).card at h
  rw [h]; simp_rw [cardFiber rig]; rw [nbr,Finset.sum_filter]
  conv_rhs => lhs; rw [show 1 = ∑ j : V n, (if j=i then 1 else 0 : ℕ) by simp]
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
  by_cases hj : j=i <;> by_cases he : (i,j) ∈ A <;> simp [hj,he]
noncomputable def permsOf (A : Board n) : Finset (Perm n) := by classical exact univ.filter (Good A)
noncomputable def cnt (A : Board n) := (permsOf A).card
noncomputable def gain (A : Board n) := ∑ e : V n × V n, (cnt (insert e A) - cnt A)
lemma mm {A : Board n} {p : Perm n} : p ∈ permsOf A ↔ Good A p := by classical simp [permsOf]
lemma rigidMatches {A : Board n} (rig : Rigid A) : permsOf A = {1} := by
  ext p; rw [mm,mem_singleton]; exact ⟨rig.2 p,fun h => h ▸ rig.1⟩
lemma rigidCnt {A : Board n} (rig : Rigid A) : cnt A = 1 := by simp [cnt,rigidMatches rig]
lemma gainEq {A : Board n} (rig : Rigid A) : gain A + n = ∑ j, w A j := by
  classical
  let K (i j : V n) := (near A j).filter (fun p => p j = i)
  have km (p : Perm n) (i j) : p ∈ K i j ↔ Near A j p ∧ p j = i := by simp [K,memNear]
  have unionEq (i j : V n) : permsOf (insert (i,j) A) = insert 1 (K i j) := by
    ext p; rw [mm,mem_insert,km]; constructor
    · intro hp
      have nearP : Near A j p := by
        intro x hx; have := hp x; simpa [hx] using this
      by_cases h : p j = i
      · exact Or.inr ⟨nearP,h⟩
      · apply Or.inl; apply rig.2; intro x; by_cases hx : x=j
        · subst x; simpa [h] using hp j
        · exact nearP x hx
    · rintro (rfl|⟨hp,h⟩) x
      · exact mem_insert_of_mem (rig.1 x)
      · by_cases hx : x=j
        · simp [hx,h]
        · exact mem_insert_of_mem (hp x hx)
  have oneK (i j : V n) : (1 : Perm n) ∈ K i j ↔ j=i := by
    rw [km]; exact ⟨And.right,fun h => ⟨fun x _ => rig.1 x,h⟩⟩
  have cell (i j : V n) : cnt (insert (i,j) A) - cnt A + (if i=j then 1 else 0) = (K i j).card := by
    rw [rigidCnt rig,cnt,unionEq]
    by_cases h : i=j
    · subst j; have mem := (oneK i i).mpr rfl; have pos := card_pos.mpr ⟨_,mem⟩
      rw [insert_eq_of_mem mem,if_pos rfl]; omega
    · rw [card_insert_of_notMem (mt (oneK i j).mp (Ne.symm h)),if_neg h]; omega
  have wcol (j : V n) : w A j = ∑ i, (K i j).card :=
    card_eq_sum_card_fiberwise (f:=fun p : Perm n => p j) (fun _ _ => mem_univ _)
  simp_rw [wcol,← cell]; rw [sum_comm]; simp [gain,Fintype.sum_prod_type,Finset.sum_add_distrib]
lemma edgeSmall {A : Board n} (rig : Rigid A) {i j} (h : j ∈ nbr A i) : w A j < w A i := by
  have := Finset.single_le_sum (f:=w A) (fun _ _ => Nat.zero_le _) h
  rw [recur rig i]; omega
def strip (d : V n → ℕ) : Board n := univ.filter (fun e => e.1.val ≤ e.2.val ∧ e.2.val ≤ e.1.val + d e.1)
lemma stripRigid (d : V n → ℕ) : Rigid (strip d) := by
  refine ⟨fun i => by simp [strip], ?_⟩
  intro p hp
  have le (i : V n) : (p i).val ≤ i.val := (mem_filter.mp (hp i)).2.1
  have eq : ∑ i, (p i).val = ∑ i : V n, i.val := Equiv.sum_comp p _
  apply Equiv.ext; intro i; exact Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun i _ => le i)).mp eq i (mem_univ i))
lemma rowCard {A : Board n} (rig : Rigid A) : A.card = ∑ i, ((nbr A i).card + 1) := by
  classical
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=univ) (f:=Prod.fst) (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro i _
  have he : (A.filter (fun e => e.1 = i)) = (insert i (nbr A i)).image (fun j => (i,j)) := by
    ext ⟨a,b⟩; simp [nbr]; constructor
    · rintro ⟨hab,rfl⟩; by_cases h : b=a <;> simp_all
    · have diag := rig.1; grind
  rw [he,card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),card_insert_of_notMem (by simp [nbr])]
lemma packIndex {i : V n} {b : Finset (V n)} (later : ∀ j ∈ b, i < j) (k : Fin b.card) :
    i.val + 1 + k.val ≤ (b.orderEmbOfFin rfl k).val := by
  obtain ⟨k,hk⟩ := k
  induction k with
  | zero => exact later _ (b.orderEmbOfFin_mem rfl _)
  | succ k ih =>
    have hp := ih (by omega)
    have hs := (b.orderEmbOfFin rfl).strictMono (show (⟨k,by omega⟩ : Fin b.card) < ⟨k+1,hk⟩ from Nat.lt_succ_self _)
    change (b.orderEmbOfFin rfl ⟨k,_⟩).val < (b.orderEmbOfFin rfl ⟨k+1,hk⟩).val at hs
    simp only at hp ⊢; omega
lemma compress {A : Board n} (rig : Rigid A) : ∃ d : V n → ℕ, (∀ i, i.val+d i<n) ∧ (strip d).card=A.card ∧ gain A ≤ gain (strip d) := by
  classical
  let s := Tuple.sortDesc (w A)
  have anti : Antitone (fun i => w A (s i)) := Tuple.antitone_sortDesc (w A)
  let b (i : V n) := (nbr A (s i)).map s.symm.toEmbedding
  have mb (i j : V n) : j ∈ b i ↔ s j ∈ nbr A (s i) := by simp [b]
  have later (i j : V n) (h : j ∈ b i) : i<j := by
    by_contra! hle; exact (edgeSmall rig ((mb i j).mp h)).not_ge (anti hle)
  let d (i : V n) := (b i).card
  have fits (i : V n) : i.val + d i < n := by
    have H := card_le_card (show b i ⊆ Ioi i from fun j h => mem_Ioi.mpr (later i j h))
    rw [Fin.card_Ioi] at H; change i.val + (b i).card < n; have := i.isLt; omega
  let slot (i : V n) (k : Fin (d i)) : V n := ⟨i.val+1+k.val,by have := fits i; have := k.isLt; omega⟩
  have slots (i : V n) : nbr (strip d) i = univ.image (slot i) := by
    ext j; simp only [nbr,mem_filter,mem_univ,true_and,strip,mem_image,exists_true_left]
    constructor
    · rintro ⟨h,lo,hi⟩; have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
      exact ⟨⟨j.val-i.val-1,by omega⟩,Fin.ext (by dsimp [slot]; omega)⟩
    · rintro ⟨k,rfl⟩; have := k.isLt
      exact ⟨(fun h => by have := congrArg Fin.val h; dsimp [slot] at this; omega),by dsimp [slot]; omega,by dsimp [slot]; omega⟩
  have inj (i : V n) : Injective (slot i) := by intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [slot] at this; omega
  have sz (i : V n) : (nbr (strip d) i).card = (nbr A (s i)).card := by
    rw [slots,card_image_of_injective _ (inj i)]; simp [d,b]
  refine ⟨d,fits,?_,?_⟩
  · rw [rowCard (stripRigid d),rowCard rig]; simp_rw [sz]; exact Equiv.sum_comp s (fun j => (nbr A j).card + 1)
  · have point (m : ℕ) (i : V n) (hi : n-i.val=m) : w A (s i) ≤ w (strip d) i := by
      induction m using Nat.strong_induction_on generalizing i with
      | ind m ih =>
        rw [recur rig,recur (stripRigid d),slots,Finset.sum_image (fun x _ y _ e => inj i e)]
        apply Nat.add_le_add_left
        have hs : ∑ j ∈ nbr A (s i), w A j = ∑ j ∈ b i, w A (s j) := by simp [b]
        rw [hs,← (b i).image_orderEmbOfFin_univ rfl,Finset.sum_image (fun x _ y _ e => ((b i).orderEmbOfFin rfl).injective e)]
        apply sum_le_sum; intro k _
        have le : slot i k ≤ (b i).orderEmbOfFin rfl k := packIndex (later i) k
        exact (anti le).trans (ih (n-(slot i k).val) (by have := (slot i k).isLt; dsimp [slot] at *; omega) (slot i k) rfl)
    have total := sum_le_sum (s:=univ) (fun i _ => point _ i rfl)
    rw [Equiv.sum_comp s (w A),← gainEq rig,← gainEq (stripRigid d)] at total; omega
def ren (s : Perm n) := Equiv.prodCongr s (Equiv.refl (V n))
def pull (s : Perm n) (E : Board n) := E.map (ren s).symm.toEmbedding
lemma mpull (s : Perm n) (E : Board n) (i j : V n) : (i,j) ∈ pull s E ↔ (s i,j) ∈ E := by simp [pull,ren]
lemma pullCnt (s : Perm n) (E : Board n) : cnt (pull s E) = cnt E := by
  classical
  apply card_bij' (fun p _ => p.trans s) (fun q _ => q.trans s.symm)
  case hi => intro p h; apply mm.mpr; intro i; exact (mpull s E (p i) i).mp (mm.mp h i)
  case hj => intro q h; apply mm.mpr; intro i; rw [mpull]; simpa using mm.mp h i
  all_goals intros; apply Equiv.ext; simp
lemma pullGain (s : Perm n) (E : Board n) : gain (pull s E) = gain E := by
  classical
  have cell (e : V n × V n) : cnt (insert ((ren s).symm e) (pull s E)) = cnt (insert e E) := by
    simpa [pull,Finset.map_insert] using pullCnt s (insert e E)
  unfold gain
  rw [← Equiv.sum_comp (ren s).symm (fun e => cnt (insert e (pull s E)) - cnt (pull s E))]; simp_rw [cell,pullCnt]
lemma normalize {E : Board n} (h : cnt E = 1) : ∃ A : Board n, Rigid A ∧ A.card = E.card ∧ gain A = gain E := by
  classical
  obtain ⟨s,hs⟩ := card_eq_one.mp h
  have only (p : Perm n) : Good E p ↔ p=s := by rw [← mm,hs,mem_singleton]
  refine ⟨pull s E,⟨fun i => (mpull ..).mpr ((only s).mpr rfl i),?_⟩,card_map _,pullGain ..⟩
  intro p hp
  have he := (only (p.trans s)).mp (fun i => (mpull s E (p i) i).mp (hp i))
  apply Equiv.ext; intro i; exact s.injective (DFunLike.congr_fun he i)
lemma cntForward (E : Board n) [DecidablePred (fun p : Perm n => ∀ i, (i,p i) ∈ E)] :
    cnt E = (univ.filter (fun p : Perm n => ∀ i, (i,p i) ∈ E)).card := by
  classical
  apply card_bij' (fun p _ => p.symm) (fun p _ => p.symm)
  case hi => intro p hp; apply mem_filter.mpr; exact ⟨mem_univ _,fun i => by simpa using mm.mp hp (p.symm i)⟩
  case hj => intro q hq; apply mm.mpr; intro i; simpa using (mem_filter.mp hq).2 (q.symm i)
  all_goals intros; rfl
end PEqualNP.Outside.L_lib_2435

open PEqualNP.Outside.L_lib_2435

theorem PEqualNP.Outside.L_lib_2435 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n
  let count := fun A : Finset (V × V) =>
    ((Finset.univ : Finset (Equiv.Perm V)).filter (fun σ => ∀ i, (i, σ i) ∈ A)).card
  let gain := fun A : Finset (V × V) =>
    ∑ e : V × V, (count (insert e A) - count A)
  ∀ E : Finset (V × V), count E = 1 →
    ∃ d : V → ℕ, (∀ i, i.val + d i < n) ∧
      let F := (Finset.univ : Finset (V × V)).filter
        (fun e => e.1.val ≤ e.2.val ∧ e.2.val ≤ e.1.val + d e.1)
      F.card = E.card ∧ count F = 1 ∧ gain E ≤ gain F) := by
  intro n V count g E hE
  classical
  have c (A : Board n) : cnt A = count A := by
    rw [cntForward]; dsimp only [count]; congr!
  have gEq (A : Board n) : gain A = g A := by
    unfold gain; dsimp only [g]; apply Finset.sum_congr (by congr!)
    intro e _; rw [c,c]; congr!
  obtain ⟨A,rig,sz,eq⟩ := normalize ((c E).trans hE)
  obtain ⟨d,hd,hsize,hgain⟩ := compress rig
  refine ⟨d,hd,?_⟩
  intro F
  have hf : F = strip d := by dsimp only [F,strip]; congr!
  rw [hf]; exact ⟨hsize.trans sz,(c _).symm.trans (rigidCnt (stripRigid d)),(gEq E).symm.le.trans (eq.symm.le.trans (hgain.trans (gEq _).le))⟩
