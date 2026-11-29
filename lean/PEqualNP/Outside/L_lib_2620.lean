import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2620
open Finset

def gain (k s : ℕ) := s + ∑ d ∈ Ico 1 k, 2^(k-1-d)*(s-d)
lemma incr (k s : ℕ) : gain k (s+1) = gain k s + 1 + ∑ d ∈ Ico 1 k, if d≤s then 2^(k-1-d) else 0 := by
  have h (d : ℕ) : 2^(k-1-d)*(s+1-d) = 2^(k-1-d)*(s-d)+(if d≤s then 2^(k-1-d) else 0) := by
    split_ifs with h
    · rw [show s+1-d=(s-d)+1 by omega,Nat.mul_add,Nat.mul_one]
    · simp [Nat.sub_eq_zero_of_le (show s+1≤d by omega),Nat.sub_eq_zero_of_le (show s≤d by omega)]
  simp only [gain,h,sum_add_distrib]; omega
lemma geom (k s : ℕ) (hs : s<k) : (∑ d ∈ Ico 1 k, if d≤s then 2^(k-1-d) else 0) + 2^(k-1-s) = 2^(k-1) := by
  induction s with
  | zero =>
    rw [sum_eq_zero (s:=Ico 1 k) (fun d hd => by have := (mem_Ico.mp hd).1; simp [show ¬d≤0 by omega])]; simp
  | succ s ih =>
    have he (d : ℕ) : (if d≤s+1 then 2^(k-1-d) else 0) = (if d≤s then 2^(k-1-d) else 0) + (if d=s+1 then 2^(k-1-(s+1)) else 0) := by by_cases h : d=s+1 <;> first | subst d; simp | split_ifs <;> omega
    have hm : s+1∈Ico 1 k := mem_Ico.mpr ⟨by omega,hs⟩
    simp only [he,sum_add_distrib,sum_ite_eq',hm,ite_true]; specialize ih (by omega)
    rw [show k-1-s=(k-1-(s+1))+1 by omega,pow_succ] at ih; omega
lemma gain_closed (k s : ℕ) (hk : 0<k) (hs : s≤k) : gain k s + 2^k = (1+2^(k-1))*s+2^(k-s) := by
  induction s with
  | zero => simp [gain]
  | succ s ih =>
    have g:=geom k s (by omega); specialize ih (by omega)
    rw [incr,Nat.mul_succ]; rw [show k-s = (k-1-s)+1 by omega,pow_succ] at ih
    rw [show k-(s+1)=k-1-s by omega]; omega
end PEqualNP.Outside.L_lib_2620
namespace PEqualNP.Outside.L_lib_2620
open Finset

def Host (k l r : ℕ) (g : Finset (Fin k) → ℕ) :=
  ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ), ∀ X,
    let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => ∀ e∈E, e.1∈A ∨ e.2.elim (fun i => i∈X) (fun h => h∈B)
    let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u+B.sum w
    (∃ A B, legal A B ∧ cost A B + g X = c) ∧ ∀ A B, legal A B → c ≤ cost A B+g X

def Cst {L : Type*} [Fintype L] (u : L → ℕ) (a : L → Bool) := ∑ i, if a i then u i else 0
def Cover {L R : Type*} {k} (link : L → Fin k ⊕ R → Prop) (X : Finset (Fin k)) (a : L → Bool) (b : R → Bool) := ∀ i j,link i j → a i=true ∨ j.elim (fun p => p∈X) (fun h => b h=true)
lemma transport {L : Type*} [Fintype L] {k l r} (e : L ≃ Fin l) (g : Finset (Fin k) → ℕ) (link : L → Fin k ⊕ Fin r → Prop) (u : L → ℕ) (w : Fin r → ℕ) (c : ℕ)
    (ok : ∀ X, (∃ a b,Cover link X a b ∧ Cst u a + Cst w b +g X=c) ∧ ∀ a b,Cover link X a b → c≤Cst u a+Cst w b+g X) : Host k l r g := by
  classical
  let E := univ.filter (fun t : Fin l × (Fin k ⊕ Fin r) => link (e.symm t.1) t.2)
  refine ⟨E,u ∘ e.symm,w,c,?_⟩; intro X
  let aa := fun (A : Finset (Fin l)) i => decide (e i∈A)
  let bb := fun (B : Finset (Fin r)) h => decide (h∈B)
  have law (A : Finset (Fin l)) (B : Finset (Fin r)) : (∀ t∈E,t.1∈A ∨ t.2.elim (fun p => p∈X) (fun h => h∈B)) ↔ Cover link X (aa A) (bb B) := by
    constructor
    · intro h i j hj; have := h (e i,j) (by simpa [E] using hj); cases j <;> simpa [aa,bb] using this
    · rintro h ⟨i,j⟩ ht; have := h (e.symm i) j ((mem_filter.mp ht).2); cases j <;> simpa [aa,bb] using this
  have co (A : Finset (Fin l)) : Cst u (aa A)=A.sum (u ∘ e.symm) := by
    have he := Equiv.sum_comp e (fun j => if j∈A then (u ∘ e.symm) j else 0)
    simpa [Cst,aa,Function.comp_def,←sum_filter] using he
  have cw (B : Finset (Fin r)) : Cst w (bb B)=B.sum w := by simp [Cst,bb,←sum_filter]
  constructor
  · obtain ⟨a,b,legal,eq⟩:=(ok X).1
    let A := univ.filter (fun j => a (e.symm j)=true); let B := univ.filter (fun j => b j=true)
    have ha : aa A=a := by funext i; simp [aa,A]
    have hb : bb B=b := by funext i; simp [bb,B]
    exact ⟨A,B,(law A B).mpr (ha ▸ hb ▸ legal),by simpa only [←co,←cw,ha,hb] using eq⟩
  · intro A B h; simpa only [co,cw] using (ok X).2 _ _ ((law A B).mp h)

abbrev LeftK (k : ℕ) := Fin k ⊕ (Fin (k-1) × Fin k)
def weight (k : ℕ) (d : Fin (k-1)) := 2^(k-1-(d.val+1))
def uK {k} : LeftK k → ℕ := Sum.elim (fun _ => 1) (fun p => weight k p.1)
def wK {k} (d : Fin (k-1)) := (d.val+1)*weight k d
def edgeK {k} : LeftK k → Fin k ⊕ Fin (k-1) → Prop := Sum.elim (fun i j => j=.inl i) (fun p j => j=.inl p.2 ∨ j=.inr p.1)
def cK (k : ℕ) := k + ∑ d : Fin (k-1),k*weight k d
lemma gain_layers (k s : ℕ) (hk : 2≤k) : gain k s=s+∑ d : Fin (k-1),weight k d*(s-(d.val+1)) := by
  unfold gain weight; congr 1; rw [Fin.sum_univ_eq_sum_range (fun d => 2^(k-1-(d+1))*(s-(d+1))),Finset.sum_Ico_eq_sum_range]; simp [Nat.add_comm]
lemma row_min {k : ℕ} (X : Finset (Fin k)) (a : Fin k → Bool) (p : ℕ) (h : ∀ i,i∉X → a i=true) : (k-X.card)*p ≤ Cst (fun _ : Fin k => p) a := by
  classical
  have sub : Xᶜ ⊆ univ.filter (fun i => a i=true) := fun i hi => mem_filter.mpr ⟨mem_univ _,h i (mem_compl.mp hi)⟩
  have sz:=card_le_card sub; rw [card_compl,Fintype.card_fin] at sz
  simpa [Cst,←sum_filter] using Nat.mul_le_mul_right p sz
lemma row_exact {k : ℕ} (X : Finset (Fin k)) (p : ℕ) : Cst (fun _ : Fin k => p) (fun i => decide (i∉X))=(k-X.card)*p := by
  classical
  have eq : univ.filter (fun i => i∉X)=Xᶜ := by ext; simp
  simp only [Cst,decide_eq_true_eq,←sum_filter,eq,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin]; rfl
lemma row_full {k : ℕ} (p : ℕ) : Cst (fun _ : Fin k => p) (fun _ => true)=k*p := by simp [Cst]
lemma layer_cost {k : ℕ} (a : LeftK k → Bool) (b : Fin (k-1) → Bool) :
  Cst uK a + Cst wK b = Cst (fun _ : Fin k => 1) (fun i => a (.inl i)) + ∑ d : Fin (k-1), (Cst (fun _ : Fin k => weight k d) (fun i => a (.inr (d,i))) + (if b d then wK d else 0)) := by
  simp [Cst,uK,Fintype.sum_sum_type,Fintype.sum_prod_type,sum_add_distrib,Nat.add_assoc]
lemma layers {k : ℕ} (hk : 2≤k) : Host k (k*k) (k-1) (fun X => gain k X.card) := by
  classical
  let e : LeftK k ≃ Fin (k*k) := Fintype.equivOfCardEq (by simp [LeftK,Fintype.card_prod,Fintype.card_sum]; rw [show k=k-1+1 by omega] <;> simp [Nat.add_mul,Nat.mul_add,Nat.add_comm])
  apply transport e _ edgeK uK wK (cK k); intro X
  have hx : X.card≤k := by simpa using X.card_le_univ
  have form (a : LeftK k → Bool) (b : Fin (k-1) → Bool) : Cst uK a+Cst wK b+gain k X.card = (Cst (fun _ : Fin k => 1) (fun i => a (.inl i)) + X.card) + ∑ d : Fin (k-1), ((Cst (fun _ : Fin k => weight k d) (fun i => a (.inr (d,i))) + (if b d then wK d else 0)) + weight k d*(X.card-(d.val+1))) := by
    rw [layer_cost,gain_layers _ _ hk]; simp only [sum_add_distrib]; omega
  constructor
  · let b := fun d : Fin (k-1) => decide (d.val+1≤X.card)
    let a : LeftK k → Bool := Sum.elim (fun i => decide (i∉X)) (fun p => if b p.1 then decide (p.2∉X) else true)
    refine ⟨a,b,?_,?_⟩
    · rintro (i|⟨d,i⟩) j hj <;> simp only [edgeK,Sum.elim_inl,Sum.elim_inr] at hj
      · subst j; simp [a]; tauto
      · rcases hj with rfl|rfl <;> cases hb : b d <;> simp [a,hb] <;> tauto
    · rw [form]; unfold cK; congr 1
      · change Cst _ (fun i : Fin k => decide (i∉X)) + X.card = k; rw [row_exact]; omega
      · apply sum_congr rfl; intro d _; by_cases hd : d.val+1≤X.card
        · simp only [a,b,decide_eq_true hd,Sum.elim_inr,ite_true,wK,row_exact]; rw [Nat.mul_comm (weight k d),←Nat.add_mul,←Nat.add_mul]; congr 1; omega
        · simp only [a,b,decide_eq_false hd,Sum.elim_inr,Bool.false_eq_true,ite_false,wK,row_full,show X.card-(d.val+1)=0 by omega,Nat.mul_zero,Nat.add_zero]
  · intro a b law; rw [form]; apply Nat.add_le_add
    · have h:=row_min X (fun i => a (.inl i)) 1 (fun i hi => (law (.inl i) (.inl i) rfl).resolve_right hi); omega
    · apply sum_le_sum; intro d _; by_cases hb : b d=true
      · have hh:=row_min X (fun i => a (.inr (d,i))) (weight k d) (fun i hi => (law (.inr (d,i)) (.inl i) (Or.inl rfl)).resolve_right hi)
        simp only [hb,ite_true,wK]; rw [Nat.mul_comm (weight k d)]; have hm:=Nat.mul_le_mul_right (weight k d) (show k≤k-X.card+(d.val+1)+(X.card-(d.val+1)) by omega); rw [Nat.add_mul,Nat.add_mul] at hm; omega
      · have ha (i : Fin k) := (law (.inr (d,i)) (.inr d) (.inr rfl)).resolve_right hb
        simp only [show (fun i : Fin k => a (.inr (d,i))) = fun _ => true from funext ha,row_full]; omega
end PEqualNP.Outside.L_lib_2620
namespace PEqualNP.Outside.L_lib_2620
open Finset

def big {α : Type*} (X : Finset α) := X.powerset.filter fun T => 2≤T.card
lemma big_card {α : Type*} (X : Finset α) : (big X).card+X.card+1=2^X.card := by
  classical
  have split := X.powerset.card_filter_add_card_filter_not (fun T => 2≤T.card)
  have eq : X.powerset.filter (fun T => ¬2≤T.card) = X.powersetCard 0 ∪ X.powersetCard 1 := by ext T; by_cases h : T⊆X <;> simp only [mem_filter,mem_powerset,mem_union,mem_powersetCard,h,true_and,false_and,or_false] <;> omega
  have dis : Disjoint (X.powersetCard 0) (X.powersetCard 1) := by rw [disjoint_left]; intro T ht ht'; have := (mem_powersetCard.mp ht).2; have := (mem_powersetCard.mp ht').2; omega
  rw [eq,card_union_of_disjoint dis,card_powersetCard,card_powersetCard] at split
  simpa [big,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using split
lemma gain_mono (k : ℕ) {s m : ℕ} (h : s≤m) : gain k s≤gain k m := Nat.add_le_add h (sum_le_sum (fun d _ => Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h d)))
lemma tight_up {k r : ℕ} (hk : 2≤k) (hr : 2^k-k-1≤r) : Host k k r (fun X => gain k X.card) := by
  classical
  let P := big (univ : Finset (Fin k))
  have cnt : P.card + k + 1=2^k := by simpa [P] using big_card (univ : Finset (Fin k))
  let e : P ↪ Fin r := (Fintype.equivFin P).toEmbedding.trans (Fin.castLEEmb (by simp; omega))
  let hit (X : Finset (Fin k)) := (univ.filter (fun T : P => ¬ Disjoint T.val X)).map e
  let link (i : Fin k) (s : Fin k ⊕ Fin r) := s=Sum.inl i ∨ ∃ T : P,i∈T.val ∧ s=Sum.inr (e T)
  let B0 := 2^(k-1)
  have row (X : Finset (Fin k)) : (k-X.card)*B0 + (hit X).card + gain k X.card = k*B0 := by
    have xk : X.card≤k := by simpa using X.card_le_univ
    have ncut := (univ : Finset P).card_filter_add_card_filter_not (fun T => ¬Disjoint T.val X)
    have deq : ((univ : Finset P).filter (fun T => Disjoint T.val X)).image Subtype.val = big Xᶜ := by
      ext T; simp only [mem_image,mem_filter,mem_univ,true_and,big,mem_powerset]
      constructor
      · rintro ⟨t,hd,rfl⟩; exact ⟨fun i hi => mem_compl.mpr (fun hh => disjoint_left.mp hd hi hh),(mem_filter.mp t.property).2⟩
      · rintro ⟨sub,sz⟩; exact ⟨⟨T,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),sz⟩⟩,disjoint_left.mpr (fun i hi hx => mem_compl.mp (sub hi) hx),rfl⟩
    have count:=congrArg Finset.card deq; rw [card_image_of_injective _ Subtype.val_injective] at count
    simp only [not_not,card_univ,Fintype.card_coe] at ncut
    have n:=big_card Xᶜ; rw [card_compl,Fintype.card_fin] at n
    have g:=gain_closed k X.card (by omega) xk
    simp only [hit,card_map]; dsimp only [B0]; rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul] at *; have := Nat.mul_le_mul_right (2^(k-1)) xk; rw [Nat.mul_comm (2^(k-1))] at g; omega
  apply transport (Equiv.refl _) _ link (fun _ => B0) (fun _ => 1) (k*B0); intro X
  constructor
  · refine ⟨fun i => decide (i∉X),fun h => decide (h∈hit X),?_,?_⟩
    · rintro i j (rfl|⟨T,hi,rfl⟩)
      · simp; tauto
      · by_cases hx : i∈X
        · right; simp only [Sum.elim_inr,decide_eq_true_eq]; exact mem_map.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,fun hd => disjoint_left.mp hd hi hx⟩,rfl⟩
        · left; simp [hx]
    · rw [row_exact]; simpa [Cst,←sum_filter] using row X
  · intro a b law
    let Z := univ.filter (fun i => a i=false)
    have sub : Z⊆X := by intro i hi; have := law i (.inl i) (Or.inl rfl); simp [(mem_filter.mp hi).2] at this; exact this
    have hZ (i : Fin k) : i∈Z ↔ a i=false := by simp [Z]
    have az : a = fun i => decide (i∉Z) := by funext i; simp [hZ]
    have subR : hit Z⊆univ.filter (fun i => b i=true) := by
      intro h hh; obtain ⟨T,hT,rfl⟩:=mem_map.mp hh
      obtain ⟨i,hi,hiZ⟩:=not_disjoint_iff.mp (mem_filter.mp hT).2
      have := law i (.inr (e T)) (Or.inr ⟨T,hi,rfl⟩); simp [(hZ i).mp hiZ] at this; exact mem_filter.mpr ⟨mem_univ _,this⟩
    have rh : (hit Z).card≤Cst (fun _ => 1) b := by simpa [Cst,←sum_filter] using card_le_card subR
    have g:=gain_mono k (card_le_card sub); have eq:=row Z; rw [az,row_exact]; omega
end PEqualNP.Outside.L_lib_2620
namespace PEqualNP.Outside.L_lib_2620
open Finset
variable {k r : ℕ}
abbrev EType (k r : ℕ) := Finset (Fin k × (Fin k ⊕ Fin r))
def Law (E : EType k r) (X A : Finset (Fin k)) (B : Finset (Fin r)) := ∀ e∈E, e.1∈A ∨ e.2.elim (fun i => i∈X) (fun h => h∈B)
def nb (E : EType k r) (t : Fin k) := univ.filter (fun i : Fin k => (t,Sum.inl i)∈E)
lemma grow (k : ℕ) (X : Finset (Fin k)) {i} (hi : i∉X) : gain k X.card < gain k (insert i X).card := by rw [card_insert_of_notMem hi,incr]; omega
lemma mate_form {E : EType k r} {u : Fin k → ℕ} {w : Fin r → ℕ} {c : ℕ}
  (ok : ∀ X, (∃ A B,Law E X A B ∧ A.sum u+B.sum w+gain k X.card=c) ∧ ∀ A B,Law E X A B → c≤A.sum u+B.sum w+gain k X.card) :
  ∃ (p : Fin k ≃ Fin k) (N : Fin r → Finset (Fin k)), ∀ Y : Finset (Fin k),
    (∑ i∈Y,u (p i)) + (∑ h ∈ univ.filter (fun h => ¬N h⊆Y),w h) + gain k Yᶜ.card = c := by
  classical
  have privateMate (i : Fin k) : ∃ t, nb E t={i} := by
    obtain ⟨A,B,ha,cost⟩:=(ok {i}).1
    have no : ¬ Law E ∅ A B := by intro hh; have := (ok ∅).2 _ _ hh; have gg := grow k ∅ (i:=i) (by simp); simp only [insert_empty_eq] at gg; omega
    by_contra! h
    apply no; rintro ⟨t,j|j⟩ ht
    · by_cases ta : t∈A
      · exact Or.inl ta
      · have ji : j=i := mem_singleton.mp ((ha (t,.inl j) ht).resolve_left ta)
        apply False.elim; apply h t; ext z; simp only [nb,mem_filter,mem_univ,true_and,mem_singleton]; constructor
        · intro hz; exact mem_singleton.mp ((ha (t,.inl z) hz).resolve_left ta)
        · rintro rfl; simpa [ji] using ht
    · exact ha _ ht
  choose p hp using privateMate
  have pi : Function.Injective p := by intro i j h; have := (hp i).symm.trans ((congrArg (nb E) h).trans (hp j)); simpa using this
  let e := Equiv.ofBijective p ⟨pi,Finite.surjective_of_injective pi⟩
  have port (i j : Fin k) : (e i,Sum.inl j)∈E ↔ j=i := by change (p i,Sum.inl j)∈E ↔ j=i; have := Finset.ext_iff.mp (hp i) j; simpa [nb] using this
  let N := fun h : Fin r => univ.filter (fun i : Fin k => (e i,Sum.inr h)∈E)
  refine ⟨e,N,?_⟩; intro Y
  let A := Y.map e.toEmbedding
  let B := univ.filter (fun h => ¬N h⊆Y)
  have aa (i : Fin k) : e i∈A ↔ i∈Y := by simp [A]
  have bb (j : Fin r) : j∈B ↔ ¬N j⊆Y := by simp [B]
  have legal : Law E Yᶜ A B := by
    rintro ⟨t,j|h⟩ ht <;> obtain ⟨i,rfl⟩:=e.surjective t
    · have eq := (port i j).mp ht; subst j; by_cases hy : i∈Y; exact Or.inl ((aa _).mpr hy); exact Or.inr (mem_compl.mpr hy)
    · by_cases hy : i∈Y; exact Or.inl ((aa _).mpr hy); exact Or.inr ((bb h).mpr (fun sub => hy (sub (mem_filter.mpr ⟨mem_univ _,ht⟩))))
  have sa : A.sum u = ∑ i∈Y,u (e i) := by simp [A]
  have floor := (ok Yᶜ).2 _ _ legal; rw [sa] at floor
  obtain ⟨A',B',leg,eq⟩:=(ok Yᶜ).1
  have chosen (i : Fin k) : e i∈A' ↔ i∈Y := by
    constructor
    · intro chosen; by_contra hy
      have law' : Law E (Yᶜ.erase i) A' B' := by
        rintro ⟨t,j|h⟩ ht
        · by_cases ha' : t∈A'; exact Or.inl ha'
          obtain ⟨v,rfl⟩:=e.surjective t; obtain rfl : j=v := (port _ _).mp ht
          exact Or.inr (mem_erase.mpr ⟨fun h => ha' (h ▸ chosen),(leg _ ht).resolve_left ha'⟩)
        · exact leg _ ht
      have aux:=(ok (Yᶜ.erase i)).2 _ _ law'; have gg:=grow k (Yᶜ.erase i) (notMem_erase i Yᶜ); rw [insert_erase (mem_compl.mpr hy)] at gg; omega
    · intro hy; exact (leg (e i,Sum.inl i) ((port _ _).mpr rfl)).resolve_right (fun hc => mem_compl.mp hc hy)
  have aa' : A=A' := by ext t; obtain ⟨i,rfl⟩:=e.surjective t; exact (aa i).trans (chosen i).symm
  have rb : B⊆B' := by
    intro j hj; have hsub := (bb j).mp hj; obtain ⟨i,hi,hy⟩ := Finset.not_subset.mp hsub
    exact (leg (e i,Sum.inr j) (mem_filter.mp hi).2).resolve_left (fun H => hy ((chosen i).mp H))
  have le : B.sum w≤B'.sum w := sum_le_sum_of_subset_of_nonneg rb (by simp)
  rw [←aa',sa] at eq; exact le_antisymm (by change _ + B.sum w + _ ≤ c; omega) floor
end PEqualNP.Outside.L_lib_2620
namespace PEqualNP.Outside.L_lib_2620
open Finset

def coeff {k r} (N : Fin r → Finset (Fin k)) (w : Fin r → ℕ) (T : Finset (Fin k)) : ℤ := ∑ h, if N h=T then (w h:ℤ) else 0
lemma coeff_sum {k r} (N : Fin r → Finset (Fin k)) (w : Fin r → ℕ) (Y : Finset (Fin k)) :
  ∑ T∈Y.powerset,coeff N w T = ∑ h, if N h⊆Y then (w h:ℤ) else 0 := by
  unfold coeff; rw [sum_comm]; simp [sum_ite_eq,mem_powerset]
lemma zeta_inj {α : Type*} [DecidableEq α] {a b : Finset α → ℤ} (h : ∀ Y : Finset α,∑ T∈Y.powerset,a T = ∑ T∈Y.powerset,b T) (T : Finset α) : a T=b T := by
  induction T using Finset.strongInductionOn
  rename_i T ih
  have ht : T∈T.powerset := mem_powerset.mpr (Subset.rfl)
  have eq : ∑ Y∈T.powerset.erase T,a Y = ∑ Y∈T.powerset.erase T,b Y := by
    apply sum_congr rfl; intro Y hy; obtain ⟨ne,sub⟩:=mem_erase.mp hy; exact ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub,ne⟩)
  have hh:=h T; rw [←sum_erase_add _ a ht,←sum_erase_add _ b ht,eq] at hh; omega

def modelC {k} (bias : Fin k → ℤ) (base : ℤ) (T : Finset (Fin k)) := 1 + (∑ i, if {i}=T then bias i else 0) + (if T=∅ then base else 0)
lemma model_sum {k} (bias : Fin k → ℤ) (base : ℤ) (Y : Finset (Fin k)) : ∑ T∈Y.powerset,modelC bias base T = (2:ℤ)^Y.card + (∑ i∈Y,bias i) + base := by
  simp only [modelC,sum_add_distrib]; rw [sum_comm (s:=Y.powerset) (t:=univ) (f:=fun T i => if {i}=T then bias i else 0)]
  simp [sum_ite_eq,sum_ite_eq',←sum_filter]
lemma tight_low {k r} (hk : 2≤k) (hh : Host k k r (fun X => gain k X.card)) : 2^k-k-1≤r := by
  classical
  obtain ⟨E,u,w,c,hc⟩:=hh
  obtain ⟨e,N,form⟩:=mate_form hc
  let D : ℤ := 1+2^(k-1)
  let bias := fun i => (u (e i):ℤ)-D
  let base : ℤ := (∑ h,w h : ℕ) + D*(k:ℤ)-(2:ℤ)^k-c
  have models (Y : Finset (Fin k)) : ∑ T∈Y.powerset,coeff N w T = ∑ T∈Y.powerset,modelC bias base T := by
    rw [model_sum,coeff_sum]; simp only [←sum_filter]
    have xk : Y.card≤k := by simpa using Y.card_le_univ
    have g:=gain_closed k (k-Y.card) (by omega) (by omega); rw [show k-(k-Y.card)=Y.card by omega] at g
    have f:=form Y; rw [card_compl,Fintype.card_fin] at f
    have cut := sum_filter_add_sum_filter_not (s:=univ) (p:=fun h => N h⊆Y) (f:=w)
    zify [xk] at g f cut
    simp only [bias,base,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_sum,D]; linarith
  have cj (T : Finset (Fin k)) (h : 2≤T.card) : coeff N w T=1 := by
    rw [zeta_inj models,modelC]; have ne : T≠∅ := by intro eq; simp [eq] at h
    have single (i : Fin k) : ({i} : Finset (Fin k)) ≠ T := by intro eq; simp [←eq] at h
    simp [single,ne]
  have allsub : big (univ : Finset (Fin k)) ⊆ univ.image N := by
    intro T ht; by_contra no; have h:=cj T (mem_filter.mp ht).2
    have nz (i : Fin r) : N i≠T := fun eq => no (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    simp [coeff,nz] at h
  have le:=(card_le_card allsub).trans card_image_le; have sz:=big_card (univ : Finset (Fin k)); simp only [card_univ,Fintype.card_fin] at le sz; omega
end PEqualNP.Outside.L_lib_2620

open PEqualNP.Outside.L_lib_2620 in
theorem PEqualNP.Outside.L_lib_2620 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : ℕ,
  let S := Finset (Fin k)
  let host := fun (l r : ℕ) (g : S → ℕ) =>
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : S,
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
        (∃ A B, legal A B ∧ cost A B + g X = c) ∧
          ∀ A B, legal A B → c ≤ cost A B + g X
  2 ≤ k →
    let g := fun X : S => X.card +
      ∑ d ∈ Finset.Ico 1 k, 2 ^ (k - 1 - d) * (X.card - d)
    (∀ r : ℕ, host k r g ↔ 2 ^ k - k - 1 ≤ r) ∧
      host (k * k) (k - 1) g) := by
  
  classical
  intro k S host hk g
  exact ⟨fun r => ⟨tight_low hk,tight_up hk⟩,layers hk⟩
