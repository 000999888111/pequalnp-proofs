import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1644_aux
open scoped Classical
abbrev Bits (m : Nat) := Finset (Fin m)
abbrev Bank (m : Nat) := Finset (Bits m)
def seed (m : Nat) : Bank m := insert ∅ (Finset.univ.image fun i => {i})
theorem rawMem (i : Fin m) : ({i} : Bits m)∈seed m := by simp [seed]
inductive Chain {m : Nat} (initial : Bank m) : Nat → Bank m → Prop
  | start : Chain initial 0 initial
  | step : Chain initial n B → a∈B → b∈B → Chain initial (n+1) (insert (a∪b) B)
theorem grow {I B : Bank m} (ch : Chain I n B) : I⊆B := by induction ch with
  | start => exact Finset.Subset.rfl
  | step _ _ _ ih => exact ih.trans (Finset.subset_insert ..)
theorem replay {I B I' : Bank m} (ch : Chain I n B) (sub : I⊆I') :
    ∃B',Chain I' n B' ∧ B⊆B' := by
  induction ch with
  | start => exact ⟨_,.start,sub⟩
  | @step n bank a b _ ha hb ih =>
    obtain ⟨z,cc,hz⟩:=ih
    exact ⟨_,.step cc (hz ha) (hz hb),Finset.insert_subset_insert _ hz⟩
theorem splice {I B D : Bank m} (first : Chain I n B) (next : Chain B t D) : Chain I (n+t) D := by
  induction next with
  | start => exact first
  | step _ ha hb ih => exact .step ih ha hb
def Has (B : Bank m) (targets : Fin n → Bits m) := ∀j,(targets j).Nonempty → targets j∈B
def Budget (targets : Fin n → Bits m) (s : Nat) := ∃ r ≤ s,∃B,Chain (seed m) r B ∧ Has B targets
theorem collect {I : Bank m} (T : Finset (Bits m)) (sub : T⊆I) (ne : T.Nonempty) :
    ∃B,Chain I (T.card-1) B ∧ T.biUnion id∈B := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at ne
  | @insert A T fr ih =>
    have ha : A∈I := sub (Finset.mem_insert_self ..)
    by_cases em:T=∅
    · subst T;simpa using (show ∃B,Chain I 0 B ∧ A∈B from ⟨I,.start,ha⟩)
    · obtain ⟨B,ch,h⟩:=ih (fun x hx => sub (Finset.mem_insert_of_mem hx)) (Finset.nonempty_iff_ne_empty.mpr em)
      have a:=grow ch ha
      have eq : (insert A T).card-1=(T.card-1)+1 := by rw [Finset.card_insert_of_notMem fr];have p:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr em);omega
      rw [eq,Finset.biUnion_insert];exact ⟨_,.step ch a h,Finset.mem_insert_self ..⟩
end PEqualNP.Outside.L_lib_1644_aux
namespace PEqualNP.Outside.L_lib_1644_aux
open scoped Classical
def Separated (P : Bank m) := ∀A∈P,∀B∈P,A≠B → Disjoint A B
def credit (P : Bank m) := ∑A∈P,(A.card-1)
theorem mergeBlocks {P : Bank m} (sep : Separated P) {X Y} (hx : X∈P) (hy : Y∈P)
    (ne : X≠Y) (nx : X.Nonempty) (ny : Y.Nonempty) :
    ∃Q : Bank m,Separated Q ∧ credit Q≤credit P+1 ∧ X∪Y∈Q ∧ ∀A∈P,∃B∈Q,A⊆B := by
  classical
  let R := (P.erase X).erase Y
  have y : Y∈P.erase X := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
  have pr {A} (a : A∈R) : A∈P := (Finset.mem_erase.mp (Finset.mem_erase.mp a).2).2
  have dis {A} (a : A∈R) : Disjoint (X∪Y) A := by
    obtain ⟨ay,h⟩:=Finset.mem_erase.mp a;obtain ⟨ax,ap⟩:=Finset.mem_erase.mp h
    exact Finset.disjoint_union_left.mpr ⟨sep X hx A ap ax.symm,sep Y hy A ap ay.symm⟩
  have fresh : X∪Y∉R := by
    intro mem;have d:=dis mem;obtain ⟨i,hi⟩:=nx
    exact Finset.disjoint_left.mp d (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hi)
  refine ⟨insert (X∪Y) R,?_,?_,Finset.mem_insert_self ..,?_⟩
  · intro A a B b ab;rcases Finset.mem_insert.mp a with rfl|a
    · rcases Finset.mem_insert.mp b with rfl|b
      · exact (ab rfl).elim
      · exact dis b
    · rcases Finset.mem_insert.mp b with rfl|b
      · exact (dis a).symm
      · exact sep A (pr a) B (pr b) ab
  · have xy:=sep X hx Y hy ne
    have a:=Finset.sum_erase_add P (fun A : Bits m => A.card-1) hx
    have b:=Finset.sum_erase_add (P.erase X) (fun A : Bits m => A.card-1) y
    unfold credit;rw [Finset.sum_insert fresh,Finset.card_union_of_disjoint xy]
    change R.sum (fun A => A.card-1)+(Y.card-1)=_ at b
    have px:=Finset.card_pos.mpr nx;have py:=Finset.card_pos.mpr ny;omega
  · intro A h
    by_cases ax:A=X
    · exact ⟨_,Finset.mem_insert_self ..,ax ▸ Finset.subset_union_left⟩
    by_cases ay:A=Y
    · exact ⟨_,Finset.mem_insert_self ..,ay ▸ Finset.subset_union_right⟩
    exact ⟨A,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ay,Finset.mem_erase.mpr ⟨ax,h⟩⟩),Finset.Subset.rfl⟩
theorem forest {B : Bank m} (ch : Chain (seed m) r B) :
    ∃P : Bank m,Separated P ∧ credit P≤r ∧ ∀A∈B,A.Nonempty → ∃T∈P,A⊆T := by
  induction ch with
  | start =>
    let P : Bank m:=Finset.univ.image fun i => {i}
    refine ⟨P,?_,?_,?_⟩
    · intro A a B b ne
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp a;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp b
      simpa using (show i≠j from fun e => ne (e ▸ rfl))
    · unfold credit;have e : ∀A∈P,A.card-1=0 := by intro A h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;simp
      rw [Finset.sum_eq_zero e]
    · intro A mem non;rcases Finset.mem_insert.mp mem with rfl|a
      · simp at non
      · exact ⟨A,a,Finset.Subset.rfl⟩
  | @step r B a b ch ha hb ih =>
    obtain ⟨P,sep,cap,old⟩:=ih
    have stay (h : (a∪b).Nonempty → ∃Z∈P,a∪b⊆Z) :
        ∃Q : Bank m,Separated Q ∧ credit Q≤r+1 ∧ ∀A∈insert (a∪b) B,A.Nonempty → ∃Z∈Q,A⊆Z := by
      refine ⟨P,sep,by omega,?_⟩
      intro A mem;rcases Finset.mem_insert.mp mem with rfl|mem
      · exact h
      · exact old _ mem
    by_cases aa:a.Nonempty
    · by_cases bb:b.Nonempty
      · obtain ⟨X,x,ax⟩:=old _ ha aa;obtain ⟨Y,y,by'⟩:=old _ hb bb
        by_cases e:X=Y
        · exact stay (fun _ => ⟨Y,y,Finset.union_subset (e ▸ ax) by'⟩)
        obtain ⟨Q,sq,cq,xy,lift⟩:=mergeBlocks sep x y e (aa.mono ax) (bb.mono by')
        refine ⟨Q,sq,by omega,?_⟩
        intro A mem non;rcases Finset.mem_insert.mp mem with rfl|mem
        · exact ⟨_,xy,Finset.union_subset_union ax by'⟩
        · obtain ⟨T,t,at'⟩:=old A mem non;obtain ⟨V,v,tv⟩:=lift T t
          exact ⟨V,v,at'.trans tv⟩
      · have em:=Finset.not_nonempty_iff_eq_empty.mp bb;apply stay;simpa [em] using old _ ha
    · have em:=Finset.not_nonempty_iff_eq_empty.mp aa;apply stay;simpa [em] using old _ hb
end PEqualNP.Outside.L_lib_1644_aux
namespace PEqualNP.Outside.L_lib_1644_aux
open scoped Classical
theorem pairBound {B : Bank m} (ch : Chain (seed m) r B) {A H} (a : A∈B) (b : H∈B)
    (aa : A.Nonempty) (bb : H.Nonempty) : (A∪H).card ≤ r+1+(if Disjoint A H then 1 else 0) := by
  obtain ⟨P,sep,cap,all⟩:=forest ch
  obtain ⟨X,x,ax⟩:=all A a aa;obtain ⟨Y,y,by'⟩:=all H b bb
  by_cases e:X=Y
  · have sub:=Finset.card_le_card (Finset.union_subset (e ▸ ax) by')
    have val : Y.card-1≤credit P := Finset.single_le_sum (f:=fun T : Bits m => T.card-1) (fun _ _ => Nat.zero_le _) y
    split <;> omega
  · have dis:=sep X x Y y e
    have d : Disjoint A H := dis.mono ax by'
    rw [if_pos d]
    have small : ({X,Y} : Bank m)⊆P := Finset.insert_subset_iff.mpr ⟨x,Finset.singleton_subset_iff.mpr y⟩
    have val:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun T : Bits m => T.card-1) small (fun _ _ _ => Nat.zero_le _)
    have nxy : X∉({Y} : Bank m) := by simp [e]
    simp only [Finset.sum_insert nxy,Finset.sum_singleton] at val
    change _ ≤ credit P at val
    have sub:=Finset.card_le_card (Finset.union_subset_union ax by')
    rw [Finset.card_union_of_disjoint dis] at sub;omega
theorem rawGroup {I : Bank m} (base : seed m⊆I) (A : Bits m) (ne : A.Nonempty) :
    ∃B,Chain I (A.card-1) B ∧ A∈B := by
  let T:=A.image (fun i => ({i} : Bits m))
  have s : T⊆I := by intro Z z;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp z;exact base (rawMem i)
  obtain ⟨B,ch,has⟩:=collect T s (ne.image _)
  have eq : T.biUnion id=A := by ext i;simp [T]
  have card : T.card=A.card := Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h)
  exact ⟨B,card ▸ ch,eq ▸ has⟩
theorem extendGroup {I : Bank m} (base : seed m⊆I) {A : Bits m} (a : A∈I) (T : Bits m) :
    ∃B,Chain I T.card B ∧ A∪T∈B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨I,by simpa using (Chain.start (initial:=I)),by simpa using a⟩
  | @insert i T fresh ih =>
    obtain ⟨B,ch,mem⟩:=ih
    have raw:=grow ch (base (rawMem i))
    rw [Finset.card_insert_of_notMem fresh]
    have eq : (A∪T)∪{i}=A∪insert i T := by ext;simp
    exact ⟨_,.step ch mem raw,eq ▸ Finset.mem_insert_self ..⟩
theorem buildPair (A H : Bits m) (aa : A.Nonempty) (bb : H.Nonempty) (bound :
    (A∪H).card ≤ s+(if Disjoint A H then 1 else 0)) :
    ∃r,r+1 ≤ s ∧ ∃B,Chain (seed m) r B ∧ A∈B ∧ H∈B := by
  by_cases d:Disjoint A H
  · obtain ⟨I,ci,a⟩:=rawGroup Finset.Subset.rfl A aa
    obtain ⟨B,ch,b⟩:=rawGroup (grow ci) H bb
    rw [if_pos d,Finset.card_union_of_disjoint d] at bound
    have p:=Finset.card_pos.mpr aa;have q:=Finset.card_pos.mpr bb
    exact ⟨_,by omega,B,splice ci ch,grow ch a,b⟩
  · let Z:=A∩H
    have ne : Z.Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp d
    obtain ⟨I,ci,z⟩:=rawGroup Finset.Subset.rfl Z ne
    obtain ⟨J,cj,aa'⟩:=extendGroup (grow ci) z (A\Z)
    obtain ⟨B,cb,bb'⟩:=extendGroup (grow (splice ci cj)) (grow cj z) (H\Z)
    have za : Z⊆A := Finset.inter_subset_left
    have zb : Z⊆H := Finset.inter_subset_right
    have ac : Z∪(A\Z)=A := by ext i;simp;grind
    have bc : Z∪(H\Z)=H := by ext i;simp;grind
    rw [ac] at aa';rw [bc] at bb'
    have card:=Finset.card_union_add_card_inter A H
    have u:=Finset.card_le_card za;have v:=Finset.card_le_card zb;have pos:=Finset.card_pos.mpr ne
    rw [if_neg d] at bound
    change _+Z.card=_ at card
    refine ⟨_,?_,B,splice (splice ci cj) cb,grow cb aa',bb'⟩
    rw [Finset.card_sdiff_of_subset za,Finset.card_sdiff_of_subset zb];omega
end PEqualNP.Outside.L_lib_1644_aux
namespace PEqualNP.Outside.L_lib_1644_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
noncomputable def sample (x : Fin m → Bool) (A : Bits m) := decide (∃i∈A,x i=true)
theorem sampleUnion (x : Fin m → Bool) (A B : Bits m) : (sample x A || sample x B)=sample x (A∪B) := by
  apply Bool.eq_iff_iff.mpr;simp only [Bool.or_eq_true,sample,decide_eq_true_eq,Finset.mem_union];grind
def readInput (x : Fin m → Bool) := List.ofFn x
def tick (w : List Bool) (g : Gate) := w++[g.op.eval (g.inputs.map fun j => w.getD j false)]
def legal (g : Gate) := g.op=.or ∧ g.inputs.length≤2
def Acc (r : Nat) (values : (Fin m → Bool) → List Bool) :=
  ∃u≤r,∃B : Bank m,Chain (seed m) u B ∧ ∃names : List (Bits m),
    (∀A∈names,A∈B) ∧ ∅∈B ∧ ∀i,values i=names.map (sample i)
theorem rawAcc (m) : Acc 0 (readInput (m:=m)) := by
  let names := List.ofFn (fun i : Fin m => ({i} : Bits m))
  refine ⟨0,le_rfl,seed m,.start,names,?_,by simp [seed],?_⟩
  · intro A h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact rawMem i
  · intro i;simp only [readInput,names,List.map_ofFn];congr 1;funext u
    simp [sample,Function.comp_def]
theorem getSample (names : List (Bits m)) (j : Nat) (i : Fin m → Bool) :
    (names.map (sample i)).getD j false=sample i (names.getD j ∅) := by
  have f : sample i ∅=false := by simp [sample]
  rw [←f];exact List.getD_map ..
theorem stepAcc {v : (Fin m → Bool) → List Bool} (ac : Acc r v) (g : Gate) (leg : legal g) : Acc (r+1) (fun i => tick (v i) g) := by
  obtain ⟨u,cap,B,ch,names,known,emp,eq⟩:=ac
  let read (j : Nat) := names.getD j ∅
  have present (j) : read j∈B := by
    unfold read;by_cases h:j<names.length
    · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using known _ (List.getElem_mem h)
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : names.length≤j),emp]
  have val j i : (v i).getD j false=sample i (read j) := by rw [eq,getSample]
  have out (D : Bank m) (a : Bits m) (r' : Nat) (cc : Chain (seed m) r' D) (bound : r'≤r+1) (sub : B⊆D) (mem : a∈D)
      (e : ∀i,g.op.eval (g.inputs.map fun j => (v i).getD j false)=sample i a) : Acc (r+1) (fun i => tick (v i) g) := by
    refine ⟨r',bound,D,cc,names++[a],?_,sub emp,?_⟩
    · intro z h;rcases List.mem_append.mp h with h|h
      · exact sub (known _ h)
      · simpa only [List.mem_singleton] using (show z∈D from (List.mem_singleton.mp h) ▸ mem)
    · intro i;simp only [tick,List.map_append,List.map_cons,List.map_nil];rw [e i,eq i]
  rcases g with ⟨op,js⟩
  obtain ⟨opEq,arity⟩:=leg;change op=.or at opEq;subst op;change js.length≤2 at arity
  cases js with
  | nil => exact out _ ∅ u ch (by omega) Finset.Subset.rfl emp (by simp [GateOp.eval,sample])
  | cons a js => cases js with
    | nil => exact out _ _ u ch (by omega) Finset.Subset.rfl (present a) (by intro i;simpa [GateOp.eval] using val a i)
    | cons b xs => cases xs with
      | cons c tail => simp at arity
      | nil =>
        apply out _ _ (u+1) (.step ch (present a) (present b)) (by omega) (Finset.subset_insert ..) (Finset.mem_insert_self ..)
        intro i;simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,id_eq,Bool.or_false,val]
        exact sampleUnion ..
theorem allWires (C : Circuit) (m : Nat) (leg : ∀g∈C.gates,legal g) :
    Acc C.size (fun x : Fin m → Bool => C.wires (readInput x)) := by
  have loop (gs : List Gate) {v : (Fin m → Bool) → List Bool} {r} (ac : Acc r v) (l : ∀g∈gs,legal g) :
      Acc (r+gs.length) (fun i => gs.foldl tick (v i)) := by
    induction gs generalizing v r with
    | nil => simpa using ac
    | cons g gs ih =>
      have next:=ih (stepAcc ac g (l _ (by simp))) (fun j h => l j (by simp [h]))
      simpa [Nat.add_assoc,Nat.add_comm 1] using next
  change Acc C.gates.length (fun x => C.gates.foldl tick (readInput x))
  simpa only [Nat.zero_add] using loop C.gates (rawAcc m) leg
end PEqualNP.Outside.L_lib_1644_aux
namespace PEqualNP.Outside.L_lib_1644_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
def testRun (gs : List Gate) (i : Fin m → Bool) := gs.foldl tick (readInput i)
def Seen (gs : List Gate) (A : Bits m) := ∃j < m+gs.length,∀i : Fin m → Bool,(testRun gs i).getD j false=sample i A
def Good (m : Nat) (gs : List Gate) := (∀g∈gs,g.op=.or ∧ g.inputs.length=2) ∧ ReadsBack m ⟨gs,0⟩
theorem runLen (gs : List Gate) (i : Fin m → Bool) : (testRun gs i).length=m+gs.length := by
  have aux (l : List Gate) (w : List Bool) : (l.foldl tick w).length=w.length+l.length := by
    induction l generalizing w with
    | nil => simp
    | cons g l ih => simp [ih,tick];omega
  simp [testRun,aux,readInput]
theorem extendRun (gs : List Gate) (g : Gate) (i : Fin m → Bool) : testRun (gs++[g]) i=tick (testRun gs i) g := by simp [testRun]
theorem extendSeen {A : Bits m} {gs} (a : Seen gs A) (g : Gate) : Seen (gs++[g]) A := by
  obtain ⟨j,hj,e⟩:=a
  refine ⟨j,by simp;omega,?_⟩
  intro i;rw [extendRun];unfold tick;rw [List.getD_append _ _ _ _ (by rw [runLen];exact hj),e]
theorem joinGate {A B : Bits m} {gs} (ok : Good m gs) (left : Seen gs A) (right : Seen gs B) :
    ∃g, Good m (gs++[g]) ∧ Seen (gs++[g]) (A∪B) := by
  obtain ⟨a,ha,ea⟩:=left;obtain ⟨b,hb,eb⟩:=right
  let g : Gate := ⟨.or,[a,b]⟩
  refine ⟨g,⟨?_,?_⟩,m+gs.length,by simp,?_⟩
  · intro z hz;rcases List.mem_append.mp hz with h|h
    · exact ok.1 z h
    · have e : z=g := by simpa using h
      simp [e,g,legal]
  · intro j hj i hi;change i∈((gs++[g]).getD j _).inputs at hi
    by_cases old:j<gs.length
    · rw [List.getD_append _ _ _ _ old] at hi;exact ok.2 j old i hi
    · have eq:j=gs.length := by simp at hj;omega
      subst j;have mem : i=a ∨ i=b := by simpa [g] using hi
      rcases mem with rfl|rfl <;> assumption
  · intro i;rw [extendRun];unfold tick
    rw [←runLen gs i,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    change ((testRun gs i).getD a false || ((testRun gs i).getD b false || false))=sample i (A∪B)
    rw [ea,eb];simpa using sampleUnion i A B
theorem emit {B : Bank m} (ch : Chain (seed m) r B) :
    ∃gs : List Gate,gs.length≤r ∧ Good m gs ∧ ∀A∈B,A.Nonempty → Seen gs A := by
  induction ch with
  | start =>
    refine ⟨[],by simp,by simp [Good,ReadsBack],?_⟩
    intro A mem ne;rcases Finset.mem_insert.mp mem with rfl|mem
    · simp at ne
    · obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp mem
      refine ⟨a.val,by simp,?_⟩
      intro i;simp [testRun,readInput,sample]
  | @step r bank a b cc ha hb ih =>
    obtain ⟨gs,cap,ok,seen⟩:=ih
    by_cases easy : a=∅ ∨ b=∅
    · refine ⟨gs,by omega,ok,?_⟩
      intro A mem ne;rcases Finset.mem_insert.mp mem with rfl|mem
      · rcases easy with e|e
        · simpa [e] using seen _ hb (by simpa [e] using ne)
        · simpa [e] using seen _ ha (by simpa [e] using ne)
      · exact seen A mem ne
    · obtain ⟨g,next,out⟩:=joinGate ok (seen _ ha (Finset.nonempty_iff_ne_empty.mpr (fun e => easy (Or.inl e)))) (seen _ hb (Finset.nonempty_iff_ne_empty.mpr (fun e => easy (Or.inr e))))
      refine ⟨gs++[g],by simp;omega,next,?_⟩
      intro A mem ne;rcases Finset.mem_insert.mp mem with rfl|mem
      · exact out
      · exact extendSeen (seen A mem ne) g
end PEqualNP.Outside.L_lib_1644_aux

namespace PEqualNP.Outside.L_lib_1644_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
abbrev Cell (m n : Nat) := Fin m × Fin n
abbrev Name (m n : Nat) := Fin m ⊕ Fin n
abbrev Side (m n : Nat) := Finset (Name m n)
abbrev Stock (m n : Nat) := Finset (Side m n)
noncomputable def entry (F : Stock m n) (j : Fin F.card) : Side m n := F.toList[j.val]'(by simpa using j.isLt)
theorem entryMem (F : Stock m n) (j : Fin F.card) : entry F j∈F := Finset.mem_toList.mp (List.getElem_mem ..)
theorem findEntry {F : Stock m n} {B : Side m n} (h : B∈F) : ∃j,entry F j=B := by
  obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp (Finset.mem_toList.mpr h)
  exact ⟨⟨i,by simpa using hi⟩,e⟩
theorem entryInj (F : Stock m n) : Function.Injective (entry F) := by
  intro i j h
  let f:=List.Nodup.getEquiv F.toList F.nodup_toList
  let a : Fin F.toList.length:=⟨i.val,by simpa using i.isLt⟩
  let b : Fin F.toList.length:=⟨j.val,by simpa using j.isLt⟩
  exact Fin.ext (congrArg (fun x : Fin F.toList.length => x.val) (f.injective (Subtype.ext (show (f a).val=(f b).val from h))))
def On (A : Side m n) (e : Cell m n) := Sum.inl e.1∈A ∨ Sum.inr e.2∈A
noncomputable def names (F : Stock m n) (T : Bits F.card) := T.biUnion (entry F)
noncomputable def probe (F : Stock m n) (e : Cell m n) (j : Fin F.card) := decide (On (entry F j) e)
noncomputable def inputs (F : Stock m n) (e : Cell m n) := F.toList.map (fun B => decide (On B e))
theorem probeInput (F : Stock m n) (e : Cell m n) : readInput (probe F e)=inputs F e := by
  apply List.ext_getElem
  · simp [readInput,inputs]
  · intro i h g;simp [inputs,readInput,probe,entry];congr 1
theorem probeOn (F : Stock m n) (e : Cell m n) (T : Bits F.card) : sample (probe F e) T=true ↔ On (names F T) e := by
  simp only [sample,probe,decide_eq_true_eq,On,names,Finset.mem_biUnion];grind
def Fits (F : Stock m n) (D : Finset (Cell m n)) (t : Cell m n → Bool) (s : Nat) :=
  ∃ (C : Circuit) (u v : Nat), ReadsBack F.card C ∧ (∀g∈C.gates,g.op=.or ∧ g.inputs.length=2) ∧
    u < F.card+C.size ∧ v < F.card+C.size ∧ C.size+1 ≤ s ∧
    ∀e∈D,(({C with output:=u} : Circuit).eval (inputs F e) && ({C with output:=v} : Circuit).eval (inputs F e))=t e
def Plan (F : Stock m n) (D : Finset (Cell m n)) (t : Cell m n → Bool) (s : Nat) :=
  ∃A H : Bits F.card,A.Nonempty ∧ H.Nonempty ∧ (A∪H).card ≤ s+(if Disjoint A H then 1 else 0) ∧
    ∀e∈D,t e=true ↔ On (names F A) e ∧ On (names F H) e
theorem readPair {F : Stock m n} {D : Finset (Cell m n)} {t : Cell m n → Bool} (pos : ∃e∈D,t e=true)
    (ok : Fits F D t s) : Plan F D t s := by
  obtain ⟨C,u,v,_,leg,_,_,cost,out⟩:=ok
  obtain ⟨r,cap,B,ch,env,known,empty,eq⟩:=allWires C F.card (fun g h => ⟨(leg _ h).1,(leg _ h).2.le⟩)
  let get (j : Nat) := env.getD j ∅
  have mem j : get j∈B := by
    unfold get;by_cases len:j<env.length
    · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem len] using known _ (List.getElem_mem len)
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : env.length≤j),empty]
  have read (j : Nat) (e : Cell m n) : ({C with output:=j} : Circuit).eval (inputs F e)=sample (probe F e) (get j) := by
    rw [←probeInput F e];change (C.wires (readInput (probe F e))).getD j false=_
    have ex : C.wires (readInput (probe F e))=env.map (sample (probe F e)) := eq (probe F e);rw [ex,getSample]
  have ev (e) (he : e∈D) : t e=true ↔ On (names F (get u)) e ∧ On (names F (get v)) e := by
    rw [←out e he,read,read];exact Bool.and_eq_true_iff.trans (and_congr (probeOn F _ _) (probeOn F _ _))
  obtain ⟨e,he,on⟩:=pos;obtain ⟨a,b⟩:=(ev e he).mp on
  have ne (Z : Bits F.card) (z : On (names F Z) e) : Z.Nonempty := by
    by_contra bad;rw [Finset.not_nonempty_iff_eq_empty.mp bad] at z;simp [names,On] at z
  have ca:=pairBound ch (mem u) (mem v) (ne _ a) (ne _ b)
  exact ⟨get u,get v,ne _ a,ne _ b,by omega,ev⟩
theorem writePair {F : Stock m n} {D : Finset (Cell m n)} {t : Cell m n → Bool} (plan : Plan F D t s) : Fits F D t s := by
  obtain ⟨A,H,aa,hh,cap,ev⟩:=plan
  obtain ⟨r,cost,B,ch,a,h⟩:=buildPair A H aa hh cap
  obtain ⟨gs,sz,good,all⟩:=emit ch
  obtain ⟨u,hu,eu⟩:=all A a aa;obtain ⟨v,hv,eh⟩:=all H h hh
  refine ⟨⟨gs,0⟩,u,v,good.2,good.1,hu,hv,by change gs.length+1 ≤ s;omega,?_⟩
  intro e de;rw [←probeInput F e]
  change ((testRun gs (probe F e)).getD u false && (testRun gs (probe F e)).getD v false)=t e
  rw [eu,eh];apply Bool.eq_iff_iff.mpr;exact Bool.and_eq_true_iff.trans ((and_congr (probeOn F _ _) (probeOn F _ _)).trans (ev e de).symm)
end PEqualNP.Outside.L_lib_1644_aux

namespace PEqualNP.Outside.L_lib_1644_aux
open scoped Classical
def Matches (F : Stock m n) (W : Side m n) (c : Name m n → Bool) (M : Stock m n) :=
  M⊆F ∧ (∀B∈M,B.card=2 ∧ B⊆W ∧ ∀a∈B,∀b∈B,c a=c b) ∧ ∀B∈M,∀B'∈M,B≠B' → Disjoint B B'
theorem assign {F : Stock m n} (W : Side m n) (U : Bits F.card) (c : Name m n → Bool)
    (cap : ∀j,(entry F j).card ≤ 2) (owner : Name m n → Fin F.card)
    (coverage : ∀a∈W,owner a∈U ∧ a∈entry F (owner a))
    (mono : ∀a∈W,∀b∈W,owner a=owner b → c a=c b) :
    ∃M,Matches F W c M ∧ W.card ≤ U.card+M.card := by
  classical
  let fiber (j : Fin F.card) := W.filter (fun a => owner a=j)
  have sub (j) : fiber j ⊆ entry F j := by intro a ha;obtain ⟨aw,eq⟩:=Finset.mem_filter.mp ha;exact eq ▸ (coverage a aw).2
  let twice:=U.filter (fun j => (fiber j).card=2)
  let M:=twice.image (entry F)
  have eqF {j} (h : j∈twice) : fiber j=entry F j := Finset.eq_of_subset_of_card_le (sub j) (by have eq:=(Finset.mem_filter.mp h).2;rw [eq];exact cap _)
  have groups : Matches F W c M := by
    refine ⟨?_,?_,?_⟩
    · intro B hb;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb;exact entryMem _ _
    · intro B hb;obtain ⟨j,jt,rfl⟩:=Finset.mem_image.mp hb;rw [←eqF jt]
      refine ⟨(Finset.mem_filter.mp jt).2,Finset.filter_subset ..,?_⟩
      intro a ha b hb;obtain ⟨aw,aj⟩:=Finset.mem_filter.mp ha;obtain ⟨bw,bj⟩:=Finset.mem_filter.mp hb
      exact mono a aw b bw (aj.trans bj.symm)
    · intro B x B' y ne;obtain ⟨i,ih,rfl⟩:=Finset.mem_image.mp x;obtain ⟨j,jh,rfl⟩:=Finset.mem_image.mp y
      rw [←eqF ih,←eqF jh];apply Finset.disjoint_left.mpr;intro a ai aj
      exact ne (congrArg (entry F) ((Finset.mem_filter.mp ai).2.symm.trans (Finset.mem_filter.mp aj).2))
  have sum : (∑j∈U,(fiber j).card)=W.card := by
    have eq : W.filter (fun a => owner a∈U)=W := Finset.filter_eq_self.mpr (fun a h => (coverage _ h).1)
    simpa only [fiber,eq] using Finset.sum_card_fiberwise_eq_card_filter W U owner
  have each (j) (h : j∈U) : (fiber j).card ≤ 1+(if (fiber j).card=2 then 1 else 0) := by
    have bound:=(Finset.card_le_card (sub j)).trans (cap _);split <;> omega
  have bill:=Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,sum] at bill
  have mc : M.card=twice.card := Finset.card_image_of_injective _ (entryInj F)
  exact ⟨M,groups,by simpa [mc,twice] using bill⟩
end PEqualNP.Outside.L_lib_1644_aux

namespace PEqualNP.Outside.L_lib_1644_aux
open scoped Classical
theorem chooseStock {F : Stock m n} {W : Side m n} {c : Name m n → Bool} {M : Stock m n}
    (sing : ∀a,{a}∈F) (good : Matches F W c M) :
    ∃U : Bits F.card,U.card+M.card=W.card ∧ (∀a,a∈W ↔ ∃j∈U,a∈entry F j) ∧
      ∀j∈U,(entry F j).Nonempty ∧ ∀a∈entry F j,∀b∈entry F j,c a=c b := by
  classical
  obtain ⟨stock,info,dis⟩:=good
  let used:=M.biUnion id
  let rem:=W \ used
  let single:=rem.image (fun a => ({a} : Side m n))
  let offer:=M∪single
  have usub : used⊆W := by intro a h;obtain ⟨B,hB,ha⟩:=Finset.mem_biUnion.mp h;exact (info _ hB).2.1 ha
  have size : used.card=2*M.card := by
    dsimp only [used];rw [Finset.card_biUnion (show (M : Set (Side m n)).PairwiseDisjoint id from dis)]
    simp only [id_eq];calc
      ∑B∈M,B.card=∑_B∈M,2 := Finset.sum_congr rfl (fun B h => (info B h).1)
      _ = _ := by simp [Nat.mul_comm]
  have apart : Disjoint M single := by
    apply Finset.disjoint_left.mpr;intro B b s;obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp s;have h:=(info _ b).1;simp at h
  have price : offer.card+M.card=W.card := by
    have re:=Finset.card_sdiff_add_card_eq_card usub
    have sc : single.card=rem.card := Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h)
    dsimp [offer];rw [Finset.card_union_of_disjoint apart,sc];change rem.card+used.card=W.card at re;omega
  have ofsub : offer⊆F := by
    intro B h;rcases Finset.mem_union.mp h with h|h
    · exact stock h
    · obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp h;exact sing a
  let U:=Finset.univ.filter (fun j => entry F j∈offer)
  have image : U.image (entry F)=offer := by
    ext B;constructor
    · intro h;obtain ⟨j,jh,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp jh).2
    · intro h;obtain ⟨j,rfl⟩:=findEntry (ofsub h);exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have uc : U.card=offer.card := by rw [←image,Finset.card_image_of_injective _ (entryInj F)]
  refine ⟨U,by omega,?_,?_⟩
  · intro a;have e : (∃B∈offer,a∈B) ↔ ∃j∈U,a∈entry F j := by rw [←image];simp
    rw [←e];constructor
    · intro aw;by_cases au:a∈used
      · obtain ⟨B,b,ab⟩:=Finset.mem_biUnion.mp au;exact ⟨B,Finset.mem_union_left _ b,ab⟩
      · exact ⟨{a},Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨aw,au⟩)),by simp⟩
    · rintro ⟨B,b,ab⟩;rcases Finset.mem_union.mp b with h|h
      · exact (info _ h).2.1 ab
      · obtain ⟨v,vr,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_singleton.mp ab).symm ▸ (Finset.mem_sdiff.mp vr).1
  · intro j jh
    rcases Finset.mem_union.mp (Finset.mem_filter.mp jh).2 with h|h
    · obtain ⟨sz,_,mono⟩:=info _ h;exact ⟨Finset.card_pos.mp (by omega),mono⟩
    · obtain ⟨v,_,eq⟩:=Finset.mem_image.mp h;rw [←eq];simp
end PEqualNP.Outside.L_lib_1644_aux

namespace PEqualNP.Outside.L_lib_1644_aux
open scoped Classical
def positives (D : Finset (Cell m n)) (t : Cell m n → Bool) := D.filter (fun e => t e=true)
def rows (P : Finset (Cell m n)) := P.image Prod.fst
def cols (P : Finset (Cell m n)) := P.image Prod.snd
def active (P : Finset (Cell m n)) : Side m n := (rows P).image Sum.inl ∪ (cols P).image Sum.inr
theorem activeL (P : Finset (Cell m n)) (i : Fin m) : Sum.inl i∈active P ↔ i∈rows P := by simp [active]
theorem activeR (P : Finset (Cell m n)) (j : Fin n) : Sum.inr j∈active P ↔ j∈cols P := by simp [active]
def Agree (D P : Finset (Cell m n)) (t : Cell m n → Bool) (c : Name m n → Bool) :=
  ∀e∈D,e.1∈rows P → e.2∈cols P → (c (Sum.inl e.1) ^^ c (Sum.inr e.2))=t e
theorem lower {F : Stock m n} {D : Finset (Cell m n)} {t : Cell m n → Bool}
    (caps : ∀B∈F,B.Nonempty ∧ B.card ≤ 2) (pos : (positives D t).Nonempty)
    (row0 : ∀i∈rows (positives D t),∃j,(i,j)∈D ∧ t (i,j)=false)
    (col0 : ∀j∈cols (positives D t),∃i,(i,j)∈D ∧ t (i,j)=false) (plan : Plan F D t s) :
    ∃c M,Agree D (positives D t) t c ∧ Matches F (active (positives D t)) c M ∧ (active (positives D t)).card ≤ s+1+M.card := by
  classical
  let P:=positives D t;let W:=active P
  obtain ⟨A,B,an,bn,cost,ev⟩:=plan
  let L:=names F A;let R:=names F B
  have apart (a) (aw : a∈W) : ¬(a∈L ∧ a∈R) := by
    cases a with
    | inl i =>
      obtain ⟨j,d,z⟩:=row0 i ((activeL ..).mp aw)
      rintro ⟨x,y⟩;have on:=(ev _ d).mpr ⟨Or.inl x,Or.inl y⟩;simp [z] at on
    | inr j =>
      obtain ⟨i,d,z⟩:=col0 j ((activeR ..).mp aw)
      rintro ⟨x,y⟩;have on:=(ev _ d).mpr ⟨Or.inr x,Or.inr y⟩;simp [z] at on
  have bothActive (e : Cell m n) (ep : e∈P) :
      (Sum.inl e.1∈L ∨ Sum.inl e.1∈R) ∧ (Sum.inr e.2∈L ∨ Sum.inr e.2∈R) := by
    obtain ⟨ed,yes⟩:=Finset.mem_filter.mp ep
    have x:=apart (Sum.inl e.1) ((activeL ..).mpr (Finset.mem_image_of_mem _ ep))
    have y:=apart (Sum.inr e.2) ((activeR ..).mpr (Finset.mem_image_of_mem _ ep))
    have on:=(ev e ed).mp yes
    change (Sum.inl e.1∈L ∨ Sum.inr e.2∈L) ∧ (Sum.inl e.1∈R ∨ Sum.inr e.2∈R) at on;tauto
  have belongs (a) (aw : a∈W) : a∈L ∨ a∈R := by
    cases a with
    | inl i => obtain ⟨e,ep,rfl⟩:=Finset.mem_image.mp ((activeL ..).mp aw);exact (bothActive e ep).1
    | inr j => obtain ⟨e,ep,rfl⟩:=Finset.mem_image.mp ((activeR ..).mp aw);exact (bothActive e ep).2
  let c (a : Name m n):=decide (a∈L)
  have colored (a) (aw : a∈W) : (a∈R ↔ a∉L) := by have p:=apart a aw;have h:=belongs a aw;tauto
  have agree : Agree D P t c := by
    intro e ed er ec
    have lv:=colored _ ((activeL ..).mpr er);have rv:=colored _ ((activeR ..).mpr ec)
    have yes:=ev e ed
    change t e=true ↔ (_∈L ∨ _∈L) ∧ (_∈R ∨ _∈R) at yes
    apply Bool.eq_iff_iff.mpr;rw [yes,lv,rv];by_cases a:Sum.inl e.1∈L <;> by_cases b:Sum.inr e.2∈L <;> simp [c,a,b]
  let U:=A∪B
  obtain ⟨j0,jmem⟩:=an
  have existsOwner (a : Name m n) : ∃j:Fin F.card,a∈W → j∈U ∧ a∈entry F j := by
    by_cases aw:a∈W
    · rcases belongs a aw with h|h
      · obtain ⟨j,ja,aj⟩:=Finset.mem_biUnion.mp h;exact ⟨j,fun _ => ⟨Finset.mem_union_left _ ja,aj⟩⟩
      · obtain ⟨j,jb,aj⟩:=Finset.mem_biUnion.mp h;exact ⟨j,fun _ => ⟨Finset.mem_union_right _ jb,aj⟩⟩
    · exact ⟨j0,fun h => (aw h).elim⟩
  choose owner cov using existsOwner
  have mono a (aw : a∈W) b (bw : b∈W) (eq : owner a=owner b) : c a=c b := by
    obtain ⟨u,ai⟩:=cov a aw;have bi:=(cov b bw).2;rw [←eq] at bi
    rcases Finset.mem_union.mp u with ja|jb
    · have al : a∈L := Finset.mem_biUnion.mpr ⟨_,ja,ai⟩;have bl : b∈L := Finset.mem_biUnion.mpr ⟨_,ja,bi⟩;simp [c,al,bl]
    · have ar : a∈R := Finset.mem_biUnion.mpr ⟨_,jb,ai⟩;have br : b∈R := Finset.mem_biUnion.mpr ⟨_,jb,bi⟩;simp [c,(colored _ aw).mp ar,(colored _ bw).mp br]
  obtain ⟨M,matchOk,paid⟩:=assign W U c (fun j => (caps _ (entryMem _ j)).2) owner cov mono
  refine ⟨c,M,agree,matchOk,?_⟩
  change W.card ≤ s+1+M.card;dsimp only [U] at paid;split at cost <;> omega
end PEqualNP.Outside.L_lib_1644_aux

namespace PEqualNP.Outside.L_lib_1644_aux
open scoped Classical
theorem upper {F : Stock m n} {D : Finset (Cell m n)} {t : Cell m n → Bool}
    (sing : ∀a,{a}∈F) (pos : (positives D t).Nonempty) (c : Name m n → Bool) (M : Stock m n)
    (agree : Agree D (positives D t) t c) (mt : Matches F (active (positives D t)) c M)
    (cost : (active (positives D t)).card ≤ s+1+M.card) : Plan F D t s := by
  classical
  let P:=positives D t;let W:=active P
  obtain ⟨U,bill,cover,mono⟩:=chooseStock sing mt
  let flag j:=∃a∈entry F j,c a=true
  let A:=U.filter flag;let B:=U.filter (fun j => ¬flag j)
  have tag {j} (ju : j∈U) {a} (ai : a∈entry F j) : flag j ↔ c a=true := by
    constructor
    · rintro ⟨b,bi,yes⟩;exact ((mono _ ju).2 a ai b bi).trans yes
    · exact fun yes => ⟨a,ai,yes⟩
  have ac a : a∈names F A ↔ a∈W ∧ c a=true := by
    constructor
    · intro h;obtain ⟨j,ja,ai⟩:=Finset.mem_biUnion.mp h;obtain ⟨ju,jf⟩:=Finset.mem_filter.mp ja
      exact ⟨(cover _).mpr ⟨j,ju,ai⟩,(tag ju ai).mp jf⟩
    · rintro ⟨aw,yes⟩;obtain ⟨j,ju,ai⟩:=(cover _).mp aw
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨ju,(tag ju ai).mpr yes⟩,ai⟩
  have bc a : a∈names F B ↔ a∈W ∧ c a=false := by
    constructor
    · intro h;obtain ⟨j,jb,ai⟩:=Finset.mem_biUnion.mp h;obtain ⟨ju,jf⟩:=Finset.mem_filter.mp jb
      exact ⟨(cover _).mpr ⟨j,ju,ai⟩,Bool.eq_false_iff.mpr (fun yes => jf ((tag ju ai).mpr yes))⟩
    · rintro ⟨aw,no⟩;obtain ⟨j,ju,ai⟩:=(cover _).mp aw
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨ju,fun yes => Bool.eq_false_iff.mp no ((tag ju ai).mp yes)⟩,ai⟩
  have ev e (he : e∈D) : t e=true ↔ On (names F A) e ∧ On (names F B) e := by
    simp only [On,ac,bc];change _ ↔ ((_∈active P ∧ _) ∨ (_∈active P ∧ _)) ∧ ((_∈active P ∧ _) ∨ (_∈active P ∧ _))
    rw [activeL,activeR]
    have live (yes : t e=true) : e.1∈rows P ∧ e.2∈cols P := by
      have ep : e∈P := Finset.mem_filter.mpr ⟨he,yes⟩
      exact ⟨Finset.mem_image_of_mem _ ep,Finset.mem_image_of_mem _ ep⟩
    by_cases er:e.1∈rows P <;> by_cases ec:e.2∈cols P
    · have eq:=agree e he er ec;rw [←eq];cases a:c (Sum.inl e.1) <;> cases b:c (Sum.inr e.2) <;> simp [er,ec]
    all_goals have z : t e≠true := by intro yes;obtain ⟨x,y⟩:=live yes;contradiction
              cases a:c (Sum.inl e.1) <;> cases b:c (Sum.inr e.2) <;> simp [z,er,ec]
  obtain ⟨e,ep⟩:=pos;obtain ⟨ed,yes⟩:=Finset.mem_filter.mp ep
  obtain ⟨x,y⟩:=(ev e ed).mp yes
  have non {T : Bits F.card} (h : On (names F T) e) : T.Nonempty := by
    by_contra emp;rw [Finset.not_nonempty_iff_eq_empty.mp emp] at h;simp [On,names] at h
  have sep : Disjoint A B := Finset.disjoint_filter_filter_not U U flag
  have all : A∪B=U := Finset.filter_union_filter_not_eq _ _
  refine ⟨A,B,non x,non y,?_,ev⟩
  rw [all,if_pos sep];omega
end PEqualNP.Outside.L_lib_1644_aux

open PEqualNP.Outside.L_lib_1644_aux in
theorem PEqualNP.Outside.L_lib_1644 : (
  let fits := fun {m n : Nat} (F : Finset (Finset (Fin m ⊕ Fin n)))
      (D : Finset (Fin m × Fin n)) (t : Fin m × Fin n → Bool) (s : Nat) =>
    let bank := fun (e : Fin m × Fin n) =>
      F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B))
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.NestedCover.ReadsBack F.card C ∧
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
      u < F.card+C.size ∧ v < F.card+C.size ∧ C.size+1 ≤ s ∧
      ∀ e ∈ D, ((({C with output := u} : PEqualNP.CircuitLowerBounds.Circuit).eval (bank e)) &&
        (({C with output := v} : PEqualNP.CircuitLowerBounds.Circuit).eval (bank e))) = t e
  ∀ (m n : Nat) (F : Finset (Finset (Fin m ⊕ Fin n)))
      (D : Finset (Fin m × Fin n)) (t : Fin m × Fin n → Bool),
    (∀ a : Fin m ⊕ Fin n, {a} ∈ F) → (∀ B ∈ F, B.Nonempty ∧ B.card ≤ 2) →
    let P := D.filter (fun e => t e = true)
    let X := P.image Prod.fst
    let Y := P.image Prod.snd
    let A := (X.image (Sum.inl : Fin m → Fin m ⊕ Fin n)) ∪
      (Y.image (Sum.inr : Fin n → Fin m ⊕ Fin n))
    P.Nonempty →
    (∀ i ∈ X, ∃ j : Fin n, (i,j) ∈ D ∧ t (i,j) = false) →
    (∀ j ∈ Y, ∃ i : Fin m, (i,j) ∈ D ∧ t (i,j) = false) →
    ∀ s : Nat, fits F D t s ↔
      ∃ (color : Fin m ⊕ Fin n → Bool) (M : Finset (Finset (Fin m ⊕ Fin n))),
        (∀ e ∈ D, e.1 ∈ X → e.2 ∈ Y →
          (color (Sum.inl e.1) ^^ color (Sum.inr e.2)) = t e) ∧
        M ⊆ F ∧ (∀ B ∈ M, B.card = 2 ∧ B ⊆ A ∧ ∀ a ∈ B, ∀ b ∈ B, color a = color b) ∧
        (∀ B ∈ M, ∀ B' ∈ M, B ≠ B' → Disjoint B B') ∧ A.card ≤ s+1+M.card
) := by
  intro fits m n F D t sing caps P X Y A pos row0 col0 s
  have decEq (p q : Prop) (d : Decidable p) (d' : Decidable q) (eq : p ↔ q) : @decide p d=@decide q d' := by
    cases d <;> cases d' <;> simp_all
  have bankEq (e : Cell m n) : F.toList.map (fun B => decide (Sum.inl e.1∈B ∨ Sum.inr e.2∈B))=inputs F e := by
    unfold inputs;apply List.map_congr_left;intro B _;exact decEq _ _ _ _ Iff.rfl
  dsimp only [fits];simp_rw [bankEq]
  change Fits F D t s ↔ _
  have existsPos : ∃e∈D,t e=true := by obtain ⟨e,ep⟩:=pos;exact ⟨e,(Finset.mem_filter.mp ep).1,(Finset.mem_filter.mp ep).2⟩
  constructor
  · intro fit
    obtain ⟨c,M,agree,⟨sub,qual,sep⟩,cost⟩:=lower caps pos row0 col0 (readPair existsPos fit)
    exact ⟨c,M,agree,sub,qual,sep,cost⟩
  · rintro ⟨c,M,agree,sub,qual,sep,cost⟩
    exact writePair (upper sing pos c M agree ⟨sub,qual,sep⟩ cost)
