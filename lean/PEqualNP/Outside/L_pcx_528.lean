import PEqualNP.Defs
import Mathlib.Algebra.Order.Chebyshev

namespace PEqualNP.Outside.L_pcx_528
open scoped BigOperators Classical
open Finset Equiv

abbrev V (n : Nat) := Fin n
abbrev Perm (n : Nat) := Equiv.Perm (V n)
abbrev Pair (n : Nat) := V n × V n

noncomputable def cnt {α : Type*} [Fintype α] (p : α → Prop) : Nat :=
  (univ.filter p).card

theorem cnt_congr {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ x, p x ↔ q x) : cnt p=cnt q := by
  classical
  unfold cnt
  congr 1
  ext x
  simp [h]

theorem cnt_sum {α : Type*} [Fintype α] (p : α → Prop) : cnt p=∑ x, if p x then 1 else 0 := by
  classical
  exact Finset.card_filter p univ

theorem total (n : Nat) : (univ : Finset (Perm n)).card=n.factorial := by simp [Fintype.card_perm,V]

theorem fibers {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (S : Finset β) :
    cnt (fun x => f x ∈ S)=∑ b ∈ S, cnt (fun x => f x=b) := by
  classical
  unfold cnt
  have h := (Finset.sum_fiberwise_eq_sum_filter (univ : Finset α) S f (fun _ => 1 : α → Nat)).symm
  simp only [← Finset.card_eq_sum_ones] at h
  convert! h using 7

theorem sameFiber {n k : Nat} (a b : Fin k → V n) (ha : Function.Injective a) (hb : Function.Injective b) :
    cnt (fun σ : Perm n => ∀ i, σ (a i)=b i)=(n-k).factorial := by
  classical
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let S : Finset (V n) := (univ.image a)ᶜ
  have cardS : S.card=n-k := by rw [Finset.card_compl,card_image_of_injective _ ha]; simp [V]
  rw [←cardS,←card_perms_of_finset]
  symm
  apply Finset.card_bijective (Equiv.mulLeft τ) (Equiv.mulLeft τ).bijective
  intro σ
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,←hτ]
  rw [mem_perms_of_finset_iff]
  constructor
  · intro h i
    apply congrArg τ
    by_contra ne
    have hno := h ne
    simp [S] at hno
  · intro h x hx
    simp only [S,Finset.mem_compl,Finset.mem_image,Finset.mem_univ,true_and,not_exists]
    intro i hix
    exact hx (hix ▸ τ.injective (h i))

theorem fiberLe {n k : Nat} (a b : Fin k → V n) (ha : Function.Injective a) :
    cnt (fun σ : Perm n => ∀ i, σ (a i)=b i)≤(n-k).factorial := by
  classical
  by_cases hb : Function.Injective b
  · exact (sameFiber a b ha hb).le
  · have imp : ∀ σ : Perm n, ¬(∀ i, σ (a i)=b i) := by
      intro σ h
      exact hb fun i j eq => ha (σ.injective ((h i).trans (eq.trans (h j).symm)))
    simp [cnt,imp]

theorem oneFiber {n} (i j : V n) : cnt (fun σ : Perm n => σ i=j)=(n-1).factorial := by
  have h := sameFiber (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ _ _ => Subsingleton.elim ..)
  simpa using h

def pairMap {n} (e : Pair n) : Fin 2 → V n := ![e.1,e.2]
def fourMap {n} (a b : Pair n) : Fin 4 → V n := ![a.1,a.2,b.1,b.2]
def images {n} (σ : Perm n) (a : Pair n) : Pair n := (σ a.1,σ a.2)
def separate {n} (e f : Pair n) := e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2

theorem injPair {n} {e : Pair n} (h : e.1≠e.2) : Function.Injective (pairMap e) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [pairMap,Ne.symm]

theorem injFour {n} {a b : Pair n} (ha : a.1≠a.2) (hb : b.1≠b.2) (sep : separate a b) :
    Function.Injective (fourMap a b) := by
  obtain ⟨a0,a1,b0,b1⟩ := sep
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [fourMap,Ne.symm]

theorem pairFiber {n} {a b : Pair n} (ha : a.1≠a.2) (hb : b.1≠b.2) :
    cnt (fun σ : Perm n => images σ a=b)=(n-2).factorial := by
  rw [←sameFiber (pairMap a) (pairMap b) (injPair ha) (injPair hb)]
  apply cnt_congr
  intro σ
  simp [images,Prod.ext_iff,Fin.forall_fin_succ,pairMap]

theorem doubleFiber {n} {a b : Pair n} (ha : a.1≠a.2) (hb : b.1≠b.2) (sep : separate a b) (c d : Pair n) :
    cnt (fun σ : Perm n => (images σ a,images σ b)=(c,d))≤(n-4).factorial := by
  refine (le_of_eq (cnt_congr (q:=fun σ : Perm n => ∀ i, σ (fourMap a b i)=fourMap c d i) ?_)).trans
    (fiberLe _ _ (injFour ha hb sep))
  intro σ
  simp [images,Prod.ext_iff,Fin.forall_fin_succ,fourMap,and_assoc]

noncomputable def entry {n} (P : Finset (Pair n)) (i j : V n) : Nat := if (i,j)∈P then 1 else 0
noncomputable def hits {n} (P : Finset (Pair n)) (σ : Perm n) := ∑ i, entry P i (σ i)
noncomputable def oddN {n} (P : Finset (Pair n)) := cnt (fun σ : Perm n => hits P σ%2=1)
noncomputable def minority {n} (P : Finset (Pair n)) := min (oddN P) (n.factorial-oddN P)

noncomputable def rect {n} (P : Finset (Pair n)) (e z : Pair n) : Prop :=
  (entry P e.1 z.1+entry P e.1 z.2+entry P e.2 z.1+entry P e.2 z.2)%2=1
noncomputable def goodCols {n} (P : Finset (Pair n)) (e : Pair n) : Finset (Pair n) := univ.filter (rect P e)
noncomputable def active {n} (P : Finset (Pair n)) (σ : Perm n) (e : Pair n) : Prop := rect P e (images σ e)
def flipped {n} (σ : Perm n) (e : Pair n) : Perm n := (Equiv.swap e.1 e.2).trans σ

theorem rect_diag_r {n} (P : Finset (Pair n)) (x : V n) (z : Pair n) : ¬rect P (x,x) z := by unfold rect;simp only;omega
theorem rect_diag_c {n} (P : Finset (Pair n)) (e : Pair n) (x : V n) : ¬rect P e (x,x) := by unfold rect;simp only;omega
theorem rect_sym_c {n} (P : Finset (Pair n)) (e z : Pair n) : rect P e z.swap ↔ rect P e z := by unfold rect;simp only [Prod.fst_swap,Prod.snd_swap];omega
theorem active_flip {n} (P : Finset (Pair n)) (σ : Perm n) (e : Pair n) :
    active P (flipped σ e) e ↔ active P σ e := by
  apply Iff.trans _ (rect_sym_c P e (images σ e))
  simp only [active,flipped,images,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,Prod.swap_prod_mk]

theorem active_other {n} (P : Finset (Pair n)) (σ : Perm n) {e f : Pair n} (sep : separate f e) :
    active P (flipped σ e) f ↔ active P σ f := by
  obtain ⟨h0,h1,h2,h3⟩ := sep
  simp [active,images,flipped,Equiv.swap_apply_of_ne_of_ne h0 h1,Equiv.swap_apply_of_ne_of_ne h2 h3]

theorem flip_twice {n} (σ : Perm n) (e : Pair n) : flipped (flipped σ e) e=σ := by ext i;simp [flipped]

theorem separate_sum {n} (i j : V n) (hne : i≠j) (f : V n → Nat) :
    ∑ x, f x=(∑ x ∈ (univ.erase i).erase j, f x)+f j+f i := by
  classical
  rw [Finset.sum_erase_add _ _ (show j∈univ.erase i by simp [hne.symm]),Finset.sum_erase_add _ _ (mem_univ i)]

theorem parity_flip {n} (P : Finset (Pair n)) (σ : Perm n) {e : Pair n}
    (hne : e.1≠e.2) (h : active P σ e) : hits P (flipped σ e)%2 ≠ hits P σ%2 := by
  classical
  have off : ∑ x ∈ (univ.erase e.1).erase e.2, entry P x (flipped σ e x) =
      ∑ x ∈ (univ.erase e.1).erase e.2, entry P x (σ x) := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨ne2,ne1,_⟩ := (show x≠e.2 ∧ x≠e.1 ∧ x∈(univ : Finset (V n)) by simpa [and_assoc] using hx)
    simp [flipped,Equiv.swap_apply_of_ne_of_ne ne1 ne2]
  unfold hits
  rw [separate_sum e.1 e.2 hne (fun i => entry P i (flipped σ e i)),off,separate_sum e.1 e.2 hne (fun i => entry P i (σ i))]
  simp only [active,rect,images] at h
  simp only [flipped,Equiv.trans_apply,Equiv.swap_apply_right,Equiv.swap_apply_left]
  omega

theorem even_count {n} (P : Finset (Pair n)) :
    cnt (fun σ : Perm n => hits P σ%2=0)=n.factorial-oddN P := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s:=univ) (fun σ : Perm n => hits P σ%2=1)
  rw [total] at h
  have hne : cnt (fun σ : Perm n => ¬hits P σ%2=1)=cnt (fun σ : Perm n => hits P σ%2=0) :=
    cnt_congr (fun _ => by omega)
  have hh : oddN P+cnt (fun σ : Perm n => ¬hits P σ%2=1)=n.factorial := by
    unfold oddN cnt
    convert! h using 6
  omega

theorem min_mismatch {n} (P : Finset (Pair n)) (k : Nat) (hk : k<2) :
    minority P ≤ cnt (fun σ : Perm n => hits P σ%2≠k) := by
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (min_le_left ..).trans (le_of_eq (cnt_congr (fun _ => by omega) : oddN P = _))
  · rw [cnt_congr (q:=fun σ : Perm n => hits P σ%2=0) (fun _ => by omega),even_count]
    exact min_le_right ..

theorem activeCount {n} (P : Finset (Pair n)) {e : Pair n} (hne : e.1≠e.2) :
    cnt (fun σ : Perm n => active P σ e)=(goodCols P e).card*(n-2).factorial := by
  classical
  have eq := fibers (fun σ : Perm n => images σ e) (goodCols P e)
  rw [cnt_congr (p:=fun σ : Perm n => active P σ e) (q:=fun σ => images σ e∈goodCols P e) (fun σ => by simp [active,goodCols]),eq]
  have one (b) (hb : b∈goodCols P e) : cnt (fun σ : Perm n => images σ e=b)=(n-2).factorial := by
    obtain ⟨x,y⟩ := b
    apply pairFiber hne
    change x≠y
    rintro rfl
    exact rect_diag_c P e x (by simpa [goodCols] using hb)
  simp +contextual [one]

theorem jointCount {n} (P : Finset (Pair n)) {a b : Pair n} (ha : a.1≠a.2) (hb : b.1≠b.2) (sep : separate a b) :
    cnt (fun σ : Perm n => active P σ a ∧ active P σ b)≤
      (goodCols P a).card*(goodCols P b).card*(n-4).factorial := by
  classical
  let S := goodCols P a ×ˢ goodCols P b
  rw [cnt_congr (q:=fun σ : Perm n => (images σ a,images σ b)∈S) (fun σ => by simp [S,active,goodCols]),fibers]
  calc
    _ ≤ ∑ _z ∈ S, (n-4).factorial := Finset.sum_le_sum (fun z _ => doubleFiber ha hb sep z.1 z.2)
    _ = _ := by simp [S,Finset.card_product]

noncomputable def editSet {n} (P : Finset (Pair n)) (R C : Finset (V n)) : Finset (Pair n) :=
  univ.filter (fun e => ¬(e∈P ↔ (e.1∈R ↔ e.2∈C)))
noncomputable def template {n} (R C : Finset (V n)) : Finset (Pair n) :=
  univ.filter fun e => (e.1∈R ↔ e.2∈C)

theorem parityTemplate {n} (R C : Finset (V n)) (σ τ : Perm n) :
    hits (template R C) σ%2=hits (template R C) τ%2 := by
  classical
  have calc' (π : Perm n) : ∃ d, hits (template R C) π + R.card + C.card = n+2*d := by
    let both (i : V n) := if i∈R ∧ π i∈C then 1 else 0
    refine ⟨∑ i,both i,?_⟩
    have sums := Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i (_ : i∈(univ : Finset (V n))) =>
      (show entry (template R C) i (π i)+(if i∈R then 1 else 0)+(if π i∈C then 1 else 0) = 1+2*both i by
        by_cases hr : i∈R <;> by_cases hc : π i∈C <;> simp [entry,template,both,hr,hc]))
    have rc : (∑ i, if i∈R then 1 else 0) = R.card := by simp
    have cc : (∑ i, if π i∈C then 1 else 0) = C.card := by
      rw [Equiv.sum_comp π (fun k => if k∈C then (1 : Nat) else 0)]
      simp
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum,rc,cc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one,hits,V] using sums
  obtain ⟨u,hu⟩ := calc' σ
  obtain ⟨v,hv⟩ := calc' τ
  omega

theorem lower {n} (P : Finset (Pair n)) (R C : Finset (V n)) :
    n*minority P≤n.factorial*(editSet P R C).card := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    let S := editSet P R C
    let k := hits (template R C) (Equiv.refl _) % 2
    have H := min_mismatch P k (Nat.mod_lt _ (by decide))
    rw [cnt_sum] at H
    have each (σ : Perm (m+1)) : (if hits P σ%2≠k then 1 else 0) ≤
        ∑ e ∈ S, if σ e.1=e.2 then 1 else 0 := by
      split
      · rename_i bad
        have ex : ∃ i : V (m+1), (i,σ i) ∈ S := by
          by_contra! h
          have eq : hits P σ=hits (template R C) σ := by
            apply Finset.sum_congr rfl
            intro i _
            have hi := h i
            simp [S,editSet] at hi
            simp only [entry,template,Finset.mem_filter,Finset.mem_univ,true_and]
            simp only [hi]
          exact bad (eq ▸ parityTemplate _ _ _ _)
        obtain ⟨i,hi⟩ := ex
        have h := Finset.single_le_sum (f:=fun e : Pair (m+1) => if σ e.1=e.2 then (1:Nat) else 0)
            (fun _ _ => Nat.zero_le _) hi
        simpa using h
      · exact Nat.zero_le _
    have aux := Finset.sum_le_sum (s:=univ) (fun σ _ => each σ)
    have bound : minority P ≤ ∑ σ : Perm (m+1), ∑ e ∈ S, if σ e.1=e.2 then 1 else 0 :=
      H.trans (by convert! aux using 6)
    rw [Finset.sum_comm] at bound
    have fiber (e : Pair (m+1)) : (∑ σ : Perm (m+1), if σ e.1=e.2 then (1:Nat) else 0)=m.factorial := by
      have h := (cnt_sum (fun σ : Perm (m+1) => σ e.1=e.2)).symm.trans (oneFiber e.1 e.2)
      convert! h using 5
    simp_rw [fiber] at bound
    simp only [Finset.sum_const,smul_eq_mul] at bound
    calc
      _ ≤ (m+1)*(S.card*m.factorial) := Nat.mul_le_mul_left _ bound
      _ = _ := by rw [Nat.factorial_succ]; dsimp [S]; ring

noncomputable def anchorR {n} (P : Finset (Pair n)) (b : V n) := univ.filter (fun i : V n => (i,b)∈P)
noncomputable def anchorC {n} (P : Finset (Pair n)) (a b : V n) :=
  univ.filter (fun j : V n => ((a,j)∈P ↔ (a,b)∈P))

theorem anchor_cell {n} (P : Finset (Pair n)) (a b i j : V n) :
    (i,j)∈editSet P (anchorR P b) (anchorC P a b) ↔ rect P (a,i) (b,j) := by
  classical
  by_cases x : (i,j)∈P <;> by_cases y : (i,b)∈P <;> by_cases z : (a,j)∈P <;> by_cases w : (a,b)∈P <;>
    simp [editSet,anchorR,anchorC,rect,entry,x,y,z,w]

theorem anchor_sum {n} (P : Finset (Pair n)) :
   ∑ anchor : Pair n, (editSet P (anchorR P anchor.2) (anchorC P anchor.1 anchor.2)).card =
   ∑ e : Pair n, (goodCols P e).card := by
  classical
  have E (a b : V n) : (editSet P (anchorR P b) (anchorC P a b)).card =
      ∑ i : V n, ∑ j : V n, if rect P (a,i) (b,j) then 1 else 0 := by
    have x := Finset.card_filter (fun e : Pair n => e ∈ editSet P (anchorR P b) (anchorC P a b)) univ
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Fintype.sum_prod_type] at x
    simpa only [anchor_cell] using x
  have D (a i : V n) : (goodCols P (a,i)).card =
       ∑ b : V n, ∑ j : V n, if rect P (a,i) (b,j) then 1 else 0 := by
    unfold goodCols
    rw [Finset.card_filter,Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [E,D]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

def Matching {n} (K : Finset (Pair n)) : Prop :=
  (∀ e∈K, e.1≠e.2) ∧ ∀ e∈K, ∀ f∈K, e≠f → separate e f
noncomputable def live {n} (P : Finset (Pair n)) (K : Finset (Pair n)) (σ : Perm n) :=
  K.filter (active P σ)
noncomputable def select {α : Type*} (s : Finset α) : Option α :=
  if h:s.Nonempty then some h.choose else none
noncomputable def turn {n} (P K : Finset (Pair n)) (σ : Perm n) : Perm n :=
  match select (live P K σ) with
  | some e => flipped σ e
  | none => σ

theorem select_mem {α} {s : Finset α} {e : α} (h : select s=some e) : e∈s := by
  unfold select at h
  split at h
  · rename_i opt
    cases h
    exact opt.choose_spec
  · contradiction

theorem live_flip {n} (P K : Finset (Pair n)) (mat : Matching K) (σ : Perm n) {e : Pair n} (he : e∈K) :
    live P K (flipped σ e)=live P K σ := by
  ext f
  simp only [live,Finset.mem_filter]
  by_cases hk : f∈K
  · by_cases hfe : f=e
    · subst f
      simp [hk,active_flip]
    · simp [hk,active_other P σ (mat.2 f hk e he hfe)]
  · simp [hk]

theorem live_turn {n} (P K : Finset (Pair n)) (mat : Matching K) (σ : Perm n) :
    live P K (turn P K σ)=live P K σ := by
  cases h : select (live P K σ) with
  | none => simp [turn,h]
  | some e =>
    have he := (Finset.mem_filter.mp (select_mem h)).1
    simpa [turn,h] using live_flip P K mat σ he

theorem turnInv {n} (P K : Finset (Pair n)) (mat : Matching K) : Function.Involutive (turn P K) := by
  intro σ
  change (match select (live P K (turn P K σ)) with | some e => flipped (turn P K σ) e | none => turn P K σ)=σ
  rw [live_turn P K mat]
  cases h : select (live P K σ) with
  | none => simp [turn,h]
  | some e => simp [turn,h,flip_twice]

theorem turn_flips {n} (P K : Finset (Pair n)) (mat : Matching K) (σ : Perm n) (h : (live P K σ).Nonempty) :
    hits P (turn P K σ)%2 ≠ hits P σ%2 := by
  have hsel : select (live P K σ)=some h.choose := by simp [select,h]
  have he := Finset.mem_filter.mp h.choose_spec
  simpa [turn,hsel] using parity_flip P σ (mat.1 _ he.1) he.2

theorem cnt_le {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ x, p x → q x) : cnt p≤cnt q := by
  classical
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨mem_univ _,h x (Finset.mem_filter.mp hx).2⟩

theorem fair {n} (P K : Finset (Pair n)) (mat : Matching K) :
    cnt (fun σ : Perm n => (live P K σ).Nonempty)≤2*minority P := by
  classical
  let parts (j : Nat) := cnt (fun σ : Perm n => (live P K σ).Nonempty ∧ hits P σ%2=j)
  have equal : parts 0=parts 1 := by
    apply Finset.card_bijective (turn P K) (turnInv P K mat).bijective
    intro σ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,live_turn P K mat]
    by_cases h : (live P K σ).Nonempty
    · have q := turn_flips P K mat σ h
      simp only [h,true_and]
      omega
    · simp [h]
  have split : cnt (fun σ : Perm n => (live P K σ).Nonempty)=parts 0+parts 1 := by
    dsimp only [parts]
    simp only [cnt_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases H : (live P K σ).Nonempty <;> by_cases par : hits P σ%2=0
    · simp [H,par]
    · simp [H,show hits P σ%2=1 by omega]
    · simp [H]
    · simp [H]
  have hodd : parts 1 ≤ oddN P := cnt_le (fun _ h => h.2)
  have heven : parts 0 ≤ n.factorial-oddN P := (cnt_le (fun _ h => h.2) : parts 0≤ _).trans (even_count P).le
  have H : parts 0 ≤ minority P := le_min (equal ▸ hodd) heven
  omega

noncomputable def I (p : Prop) : Nat := if p then 1 else 0
theorem cntI {α : Type*} [Fintype α] (h : α → Prop) : cnt h=∑ x, I (h x) := cnt_sum h
theorem Iand (p q : Prop) : I (p∧q)=I p*I q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [I,hp,hq]

noncomputable def N {n} (P : Finset (Pair n)) (e : Pair n) := cnt (fun σ : Perm n => active P σ e)
noncomputable def N2 {n} (P : Finset (Pair n)) (e f : Pair n) := cnt (fun σ : Perm n => active P σ e ∧ active P σ f)
noncomputable def T {n} (P K : Finset (Pair n)) := ∑ e ∈ K, N P e
noncomputable def Y {n} (P K : Finset (Pair n)) (σ : Perm n) := (live P K σ).card

theorem Ysum {n} (P K : Finset (Pair n)) (σ : Perm n) : Y P K σ=∑ e ∈ K, I (active P σ e) := by
  unfold Y live I
  rw [Finset.card_filter]

theorem first_moment {n} (P K : Finset (Pair n)) : ∑ σ, Y P K σ=T P K := by
  unfold T N
  simp_rw [Ysum,cntI]
  rw [Finset.sum_comm]

theorem second_moment {n} (P K : Finset (Pair n)) :
    (∑ σ, (Y P K σ)^2) = ∑ e∈K, ∑ f∈K, N2 P e f := by
  unfold N2
  simp_rw [Ysum,sq,Finset.sum_mul,Finset.mul_sum,cntI,Iand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]

theorem factorial_ratio {n} (h : 4≤n) : n.factorial*(n-4).factorial≤6*((n-2).factorial)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have d4 : 4+k-4=k := by omega
  have d2 : 4+k-2=k+2 := by omega
  rw [d4,d2,show 4+k=k+4 by omega]
  simp only [Nat.factorial_succ,sq]
  have poly : (k+4)*(k+3)≤6*((k+2)*(k+1)) := by nlinarith
  have mult := Nat.mul_le_mul_right ((k+2)*(k+1)*k.factorial*k.factorial) poly
  nlinarith only [mult]

theorem offDiag {n} (P : Finset (Pair n)) {e f : Pair n}
    (he : e.1≠e.2) (hf : f.1≠f.2) (sep : separate e f) :
    n.factorial*N2 P e f ≤ 6*N P e*N P f := by
  have hn : 4≤n := by simpa [V] using Fintype.card_le_of_injective (fourMap e f) (injFour he hf sep)
  have h := Nat.mul_le_mul_left n.factorial (jointCount P he hf sep)
  unfold N2 N
  rw [activeCount P he,activeCount P hf]
  refine h.trans ?_
  have hh := Nat.mul_le_mul_left ((goodCols P e).card*(goodCols P f).card) (factorial_ratio hn)
  nlinarith only [hh]

theorem moments {n} (P K : Finset (Pair n)) (mat : Matching K) :
    n.factorial*(∑ σ, (Y P K σ)^2) ≤ n.factorial*T P K+6*(T P K)^2 := by
  classical
  rw [second_moment,Finset.mul_sum]
  have every (e) (he : e∈K) (f) (hf : f∈K) : n.factorial*N2 P e f ≤
      (if e=f then n.factorial*N P e else 0)+6*N P e*N P f := by
    by_cases h : e=f
    · subst f
      have eq : N2 P e e=N P e := cnt_congr (fun _ => and_self_iff)
      simp [eq]
    · simpa [h] using offDiag P (mat.1 _ he) (mat.1 _ hf) (mat.2 _ he _ hf h)
  calc
    _ ≤ ∑ e∈K, ∑ f∈K, ((if e=f then n.factorial*N P e else 0)+6*N P e*N P f) := by
      apply Finset.sum_le_sum
      intro e he
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (every e he)
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,←Finset.mul_sum]
      have diag : (∑ e∈K, if e∈K then n.factorial*N P e else 0) = n.factorial*T P K := by
        unfold T
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i hi => by simp [hi])
      rw [diag,←Finset.sum_mul,←Finset.mul_sum]
      simp [T,sq,mul_assoc]

theorem sparse_matching {n} (P K : Finset (Pair n)) (mat : Matching K)
    (small : 144*minority P≤n.factorial) : T P K≤4*minority P := by
  classical
  let A := univ.filter fun σ : Perm n => (live P K σ).Nonempty
  have cutoff (σ : Perm n) (h : ¬(live P K σ).Nonempty) : Y P K σ=0 := by
    simp [Y,Finset.not_nonempty_iff_eq_empty.mp h]
  have truncate1 : ∑ σ∈A,Y P K σ=T P K := by
    rw [←first_moment]
    unfold A
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun σ _ => by by_cases h : (live P K σ).Nonempty <;> simp_all)
  have truncate2 : (∑ σ∈A,(Y P K σ)^2)=∑ σ,(Y P K σ)^2 := by
    unfold A
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun σ _ => by by_cases h : (live P K σ).Nonempty <;> simp_all)
  have cauchy := sq_sum_le_card_mul_sum_sq (s:=A) (f:=Y P K)
  rw [truncate1,truncate2] at cauchy
  have Pbound : A.card≤2*minority P := by
    dsimp only [A]
    have h := fair P K mat
    unfold cnt at h
    convert! h using 5
  have H := Nat.mul_le_mul_left n.factorial (cauchy.trans (Nat.mul_le_mul_right _ Pbound))
  have J := Nat.mul_le_mul_left (2*minority P) (moments P K mat)
  by_cases nz : T P K=0
  · simp [nz]
  have h0 : (n.factorial*T P K)*(T P K) ≤ (2*minority P*(n.factorial+6*T P K))*(T P K) := by
    calc
      _ ≤ n.factorial*(2*minority P*(∑ σ,(Y P K σ)^2)) := by simpa only [sq,Nat.mul_assoc] using H
      _ = 2*minority P*(n.factorial*(∑ σ,(Y P K σ)^2)) := by ring
      _ ≤ _ := by nlinarith only [J]
  have cancelled := Nat.le_of_mul_le_mul_right h0 (Nat.pos_of_ne_zero nz)
  have hs : 24*minority P≤n.factorial := by omega
  have hl := Nat.mul_le_mul_right (T P K) hs
  have final : T P K*n.factorial≤(4*minority P)*n.factorial := by nlinarith only [cancelled,hl]
  exact Nat.le_of_mul_le_mul_right final (Nat.factorial_pos _)

def color {n} [NeZero n] (e : Pair n) : V n × Bool := (e.1+e.2,decide (e.1<e.2))
noncomputable def pairs (n : Nat) : Finset (Pair n) := univ.filter fun e => e.1≠e.2
noncomputable def block {n} [NeZero n] (c : V n × Bool) := (pairs n).filter (fun e => color e=c)

theorem block_matching {n} [NeZero n] (k : V n × Bool) : Matching (block k) := by
  classical
  have hm {e} (he : e∈block k) : e.1≠e.2 ∧ color e=k := by simpa [block,pairs] using he
  refine ⟨fun _ he => (hm he).1,?_⟩
  rintro ⟨a,b⟩ he ⟨c,d⟩ hf ne
  have eq := (hm he).2.trans (hm hf).2.symm
  have hs : a+b=c+d := congrArg Prod.fst eq
  have ho : (a<b ↔ c<d) := by simpa [color] using Bool.eq_iff_iff.mp (congrArg Prod.snd eq)
  have heq : a≠b := (hm he).1
  have same : ¬(a=c ∧ b=d) := by rintro ⟨rfl,rfl⟩;exact ne rfl
  have reverse : ¬(a=d ∧ b=c) := by
    rintro ⟨rfl,rfl⟩
    rcases lt_or_gt_of_ne heq with h|h
    · exact (not_lt_of_gt h) (ho.mp h)
    · exact (not_lt_of_gt h) (ho.mpr h)
  change a≠c ∧ a≠d ∧ b≠c ∧ b≠d
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    exact same ⟨h,add_left_cancel (h ▸ hs)⟩
  · intro h
    have hsum : a+b=d+c := hs.trans (add_comm c d)
    exact reverse ⟨h,add_left_cancel (h ▸ hsum)⟩
  · intro h
    have hsum : a+b=d+c := hs.trans (add_comm c d)
    exact reverse ⟨add_right_cancel (h ▸ hsum),h⟩
  · intro h
    exact same ⟨add_right_cancel (h ▸ hs),h⟩

theorem zero_diag {n} (P : Finset (Pair n)) (i : V n) :
    N P (i,i)=0 ∧ (goodCols P (i,i)).card=0 := by
  simp [N,cnt,active,goodCols,rect_diag_r]

theorem allRows {n} [NeZero n] (P : Finset (Pair n)) (small : 144*minority P≤n.factorial) :
    (n-2).factorial*(∑ e : Pair n, (goodCols P e).card) ≤ 8*n*minority P := by
  classical
  have allColors : (∑ k : V n × Bool, T P (block k)) = ∑ e : Pair n,N P e := by
    unfold T block
    rw [Finset.sum_fiberwise_of_maps_to (fun e (_ : e∈pairs n) => mem_univ (color e))]
    unfold pairs
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases h : i=j
    · subst j
      simp [zero_diag]
    · simp [h]
  have bound := Finset.sum_le_sum (s:=univ) (fun k (_ : k∈(univ : Finset (V n × Bool))) =>
    sparse_matching P (block k) (block_matching k) small)
  rw [allColors] at bound
  have one (e : Pair n) : N P e=(n-2).factorial*(goodCols P e).card := by
    obtain ⟨i,j⟩ := e
    by_cases h : i=j
    · subst j
      simp [zero_diag]
    · simpa [N,mul_comm] using activeCount P (e:=(i,j)) h
  simp_rw [one,←Finset.mul_sum] at bound
  calc
    _ ≤ 4*((n*2)*minority P) := by simpa [V,Fintype.card_prod] using bound
    _ = _ := by ring

theorem width {n : Nat} (h : 0<n) : n.factorial ≤ (n-2).factorial*(n*n) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => decide
    | succ k =>
      simp only [Nat.factorial_succ,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      nlinarith only [Nat.zero_le ((k+2)*k.factorial)]

theorem upper {n} (P : Finset (Pair n)) (small : 144*minority P≤n.factorial) :
    ∃ R C : Finset (V n), n.factorial*(editSet P R C).card≤8*n*minority P := by
  classical
  by_cases hn : n=0
  · subst n
    exact ⟨∅,∅,by simp [editSet,V]⟩
  have : NeZero n := ⟨hn⟩
  let cost (e : Pair n) := (editSet P (anchorR P e.2) (anchorC P e.1 e.2)).card
  obtain ⟨p,hp,lo⟩ := Finset.exists_min_image (univ : Finset (Pair n)) cost Finset.univ_nonempty
  refine ⟨anchorR P p.2,anchorC P p.1 p.2,?_⟩
  change n.factorial*cost p≤_
  have avg := Finset.sum_le_sum (s:=univ) (fun e he => lo e he)
  have A : (n*n)*cost p≤∑ e : Pair n,(goodCols P e).card := by
    rw [←anchor_sum]
    simpa [cost,Pair,V,Fintype.card_prod] using avg
  calc
    _ ≤ (n-2).factorial*(n*n)*cost p := Nat.mul_le_mul_right _ (width (Nat.pos_of_ne_zero hn))
    _ = (n-2).factorial*((n*n)*cost p) := Nat.mul_assoc ..
    _ ≤ (n-2).factorial*(∑ e : Pair n,(goodCols P e).card) := Nat.mul_le_mul_left _ A
    _ ≤ _ := allRows P small

end PEqualNP.Outside.L_pcx_528

open PEqualNP.Outside.L_pcx_528 in
theorem PEqualNP.Outside.L_pcx_528 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  ∀ P : Finset (V × V),
    let L := n.factorial
    let odd := (Finset.univ.filter (fun σ : Equiv.Perm V =>
      (Finset.univ.filter (fun i : V => (i, σ i) ∈ P)).card % 2 = 1)).card
    let v := min odd (L-odd)
    let edits := fun (R C : Finset V) =>
      (Finset.univ.filter (fun e : V × V =>
        ¬ ((e ∈ P) ↔ (e.1 ∈ R ↔ e.2 ∈ C)))).card
    (∀ R C, n*v ≤ L*edits R C) ∧
      (144*v ≤ L → ∃ R C, L*edits R C ≤ 8*n*v)) := by
  classical
  intro n
  dsimp only
  intro P
  let _ : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hit (σ : Perm n) : (Finset.univ.filter (fun i : V n => (i,σ i)∈P)).card=hits P σ := by
    unfold hits entry
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases z : (i,σ i)∈P <;> simp [z]
  have odd : (Finset.univ.filter (fun σ : Perm n =>
      (Finset.univ.filter (fun i : V n => (i,σ i)∈P)).card % 2 = 1)).card=oddN P := by
    unfold oddN cnt
    congr 1
    ext σ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hit]
  rw [odd]
  constructor
  · intro R C
    have H := lower P R C
    unfold minority editSet at H
    convert! H using 7
  · intro h
    obtain ⟨R,C,H⟩ := upper P h
    refine ⟨R,C,?_⟩
    unfold minority editSet at H
    convert! H using 7
