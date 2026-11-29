import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.PromiseN


namespace PEqualNP.Outside.L_meta_60597_aux
abbrev Col (n : Nat) := BitVec n

def formed (a b z : Col n) := z=(a &&& b) ∨ z=(a ||| b) ∨ (a=b ∧ z = ~~~a)

inductive Live (g : Col n) : Nat → Finset (Col n) → Prop where
  | done : Live g 0 {g}
  | wait {k S} : Live g k S → Live g (k+1) S
  | step {k S D a b z} (ha : a∈S) (hb : b∈S) (gate : formed a b z)
      (new : z∉S) (nz : z≠0) (nt : z ≠ ~~~0) (drops : D⊆{a,b})
      (more : Live g k (insert z (S\D))) : Live g (k+1) S

theorem sizeLimit (h : Live g k S) : S.card≤k+1 := by
  induction h with
  | done => simp
  | wait _ ih => omega
  | @step k S D a b z ha hb gate new nz nt drops more ih =>
    have ds : D⊆S := drops.trans (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    have dz : z∉S\D := fun m => new (Finset.mem_sdiff.mp m).1
    rw [Finset.card_insert_of_notMem dz] at ih
    have sum:=Finset.card_sdiff_add_card_eq_card ds
    have count:=Finset.card_le_card drops
    have bound:=Finset.card_insert_le a ({b} : Finset _)
    simp only [Finset.card_singleton] at bound;omega

def sees (S : Finset (Col n)) (i j : Fin n) := ∃ x∈S,x[i.val]≠x[j.val]
theorem distinguished {g : Col n} (h : Live g k S) (i j : Fin n) (diff : g[i.val]≠g[j.val]) : sees S i j := by
  induction h with
  | done => exact ⟨g,Finset.mem_singleton_self _,diff⟩
  | wait _ ih => exact ih
  | @step k S D a b z ha hb gate new nz nt drops more ih =>
    obtain ⟨w,hw,hne⟩:=ih
    rcases Finset.mem_insert.mp hw with rfl|mem
    · by_cases ea:a[i.val]=a[j.val]
      · by_cases eb:b[i.val]=b[j.val]
        · exfalso;apply hne
          rcases gate with eq|eq|⟨_,eq⟩
          · simp only [eq,BitVec.getElem_and,ea,eb]
          · simp only [eq,BitVec.getElem_or,ea,eb]
          · simp only [eq,BitVec.getElem_not,ea]
        · exact ⟨b,hb,eb⟩
      · exact ⟨a,ha,ea⟩
    · exact ⟨w,(Finset.mem_sdiff.mp mem).1,hne⟩
end PEqualNP.Outside.L_meta_60597_aux

namespace PEqualNP.Outside.L_meta_60597_aux
def active (z : Col n) := z≠0 ∧ z ≠ ~~~0
def known (A : Finset (Col n)) (z : Col n) := z∈A ∨
  ∃ a∈A,∃ b∈A,active a ∧ active b ∧ formed a b z
def evalOp (o : Nat) (a b : Col n) := if o=0 then a &&& b else if o=1 then a ||| b else if o=3 then ~~~a else ~~~0

theorem knownOp {A : Finset (Col n)} (z0 : (0 : Col n)∈A) (z1 : (~~~0 : Col n)∈A)
    (o : Nat) {a b} (ha : a∈A) (hb : b∈A) : known A (evalOp o a b) := by
  by_cases p:o=0
  · rw [evalOp,if_pos p]
    by_cases a0:a=0
    · exact Or.inl (by simpa [a0] using z0)
    by_cases a1:a= ~~~0
    · exact Or.inl (by simpa [a1] using hb)
    by_cases b0:b=0
    · exact Or.inl (by simpa [b0] using z0)
    by_cases b1:b= ~~~0
    · exact Or.inl (by simpa [b1] using ha)
    exact Or.inr ⟨a,ha,b,hb,⟨a0,a1⟩,⟨b0,b1⟩,Or.inl rfl⟩
  by_cases q:o=1
  · rw [evalOp,if_neg p,if_pos q]
    by_cases a0:a=0
    · exact Or.inl (by simpa [a0] using hb)
    by_cases a1:a= ~~~0
    · exact Or.inl (by simpa [a1] using z1)
    by_cases b0:b=0
    · exact Or.inl (by simpa [b0] using ha)
    by_cases b1:b= ~~~0
    · exact Or.inl (by simpa [b1] using z1)
    exact Or.inr ⟨a,ha,b,hb,⟨a0,a1⟩,⟨b0,b1⟩,Or.inr (Or.inl rfl)⟩
  by_cases r:o=3
  · rw [evalOp,if_neg p,if_neg q,if_pos r]
    by_cases a0:a=0
    · exact Or.inl (by simpa [a0] using z1)
    by_cases a1:a= ~~~0
    · exact Or.inl (by simpa [a1] using z0)
    exact Or.inr ⟨a,ha,a,ha,⟨a0,a1⟩,⟨a0,a1⟩,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  exact Or.inl (by simpa [evalOp,p,q,r] using z1)

theorem backOne {A T : Finset (Col n)} {z g} (kz : known A z)
    (sub : T⊆insert z A) (clean : ∀ x∈T,active x) (run : Live g k T) :
    ∃ U⊆A,(∀ x∈U,active x) ∧ Live g (k+1) U := by
  by_cases inc:T⊆A
  · exact ⟨T,inc,clean,run.wait⟩
  have zmem : z∈T := by
    by_contra no;apply inc;intro x hx;rcases Finset.mem_insert.mp (sub hx) with rfl|h
    · exact (no hx).elim
    · exact h
  have za : z∉A := fun h => inc (sub.trans (Finset.insert_subset h (by rfl)))
  obtain ⟨a,ha,b,hb,aa,ab,made⟩:=kz.resolve_left za
  let U:=T.erase z ∪ {a,b}
  let D:=({a,b} : Finset (Col n))\T
  have us : U⊆A := by
    apply Finset.union_subset _ (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    intro x hx;exact (Finset.mem_insert.mp (sub (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
  have uc : ∀ x∈U,active x := by
    intro x hx;rcases Finset.mem_union.mp hx with l|r
    · exact clean x (Finset.mem_of_mem_erase l)
    · rcases Finset.mem_insert.mp r with rfl|v
      · exact aa
      · exact Finset.mem_singleton.mp v ▸ ab
  have emit : insert z (U\D)=T := by
    ext x;by_cases eq:x=z <;> simp [U,D,eq,Finset.mem_erase,zmem] <;> tauto
  refine ⟨U,us,uc,Live.step (D:=D) (a:=a) (b:=b) (z:=z) ?_ ?_ made (fun h => za (us h)) (clean z zmem).1 (clean z zmem).2 Finset.sdiff_subset ?_⟩
  · simp [U]
  · simp [U]
  · rwa [emit]
end PEqualNP.Outside.L_meta_60597_aux

namespace PEqualNP.Outside.L_meta_60597_aux
open PEqualNP.Library.LRAT.LinkN
def table (f : Fin n → Bool) : Col n := (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)
theorem atTable (f : Fin n → Bool) (i : Fin n) : (table f)[i.val]=f i := by
  change (table f).getLsbD i.val=f i
  rw [table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem _ _ (by simp)]
  simp

def raw (pick : Fin w → Nat) (i : Nat) := table (fun j => (pick j).testBit i)
def wave (pick : Fin w → Nat) (M : Model) (i : Nat) := table (fun j => M.w i (pick j))
def tap (pick : Fin w → Nat) (M : Model) (n j k : Nat) := table (fun t => M.sv n j k (pick t))
def base (pick : Fin w → Nat) (n : Nat) : Finset (Col w) := {0,~~~0} ∪ (Finset.range n).image (raw pick)
def avail (pick : Fin w → Nat) (M : Model) (n : Nat) : Nat → Finset (Col w)
  | 0 => base pick n
  | j+1 => insert (wave pick M j) (avail pick M n j)

theorem baseSub (pick : Fin w → Nat) (M : Model) (n j : Nat) : base pick n ⊆ avail pick M n j := by
  induction j with
  | zero => exact Finset.Subset.rfl
  | succ j ih => exact ih.trans (Finset.subset_insert ..)

theorem haveWave (pick : Fin w → Nat) (M : Model) (n i j : Nat) (lt : i<j) : wave pick M i∈avail pick M n j := by
  induction j with
  | zero => omega
  | succ j ih => by_cases eq:i=j
                 · subst i;exact Finset.mem_insert_self ..
                 · exact Finset.mem_insert_of_mem (ih (by omega))

theorem tapAvail (pick : Fin w → Nat) (M : Model) (n j k : Nat) : tap pick M n j k∈avail pick M n j := by
  by_cases low:k<n
  · have e : tap pick M n j k=raw pick k := by simp only [tap,Model.sv,if_pos low,raw]
    rw [e];apply baseSub;exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr low,rfl⟩)
  by_cases mid:k<n+j
  · have e : tap pick M n j k=wave pick M (k-n) := by simp only [tap,Model.sv,if_neg low,if_pos mid,wave]
    rw [e];exact haveWave _ _ _ _ _ (by omega)
  · have e : tap pick M n j k=0 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi;change (table _)[i]=_;rw [atTable (i:=⟨i,hi⟩)];simp [Model.sv,low,mid]
    rw [e];apply baseSub;simp [base]

theorem walk {M : Model} {R : Nat → Prop} (ok : Valid n s g R M)
    (pick : Fin w → Nat) (legal : ∀ i,R (pick i)) (j : Nat) (hj : j<s) :
    known (avail pick M n j) (wave pick M j) := by
  let A:=avail pick M n j
  have ops : wave pick M j=evalOp (M.op j) (tap pick M n j (M.s1 j)) (tap pick M n j (M.s2 j)) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have h:=ok.w_eq j hj (pick ⟨i,hi⟩) (legal ⟨i,hi⟩)
    change (table _)[i]=_;rw [atTable (i:=⟨i,hi⟩)]
    simp only [evalOp,gfun,tap] at h ⊢
    split <;> rename_i c <;> simp only [c,ite_true,ite_false] at h ⊢
    all_goals repeat' first | split <;> rename_i cc <;> simp only [cc,ite_true,ite_false] at h ⊢
    all_goals first | simpa [BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,atTable (i:=⟨i,hi⟩)] using h | simpa only [BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,BitVec.getElem_zero,atTable (i:=⟨i,hi⟩)] using h
  rw [ops];apply knownOp _ _ _ (tapAvail ..) (tapAvail ..)
  · apply baseSub;simp [base]
  · apply baseSub;simp [base]

theorem rewind {M : Model} {R : Nat → Prop} (ok : Valid n s g R M)
    (pick : Fin w → Nat) (legal : ∀ i,R (pick i)) (nontr : active (table (fun i => g (pick i)))) :
    ∃ U⊆base pick n,(∀ x∈U,active x) ∧ Live (table (fun i => g (pick i))) s U := by
  let G:=table (fun i => g (pick i))
  have output : tap pick M n s M.so=G := by unfold tap G;congr 1;funext i;exact ok.out_eq _ (legal i)
  have go (j : Nat) (hj : j ≤ s) : ∃ U⊆avail pick M n j,(∀ x∈U,active x) ∧ Live G (s-j) U := by
    induction d:s-j generalizing j with
    | zero =>
      have eq:j=s := by omega
      subst j
      refine ⟨{G},Finset.singleton_subset_iff.mpr (output ▸ tapAvail pick M n s M.so),?_,Live.done⟩
      simpa using nontr
    | succ d ih =>
      have lt:j<s := by omega
      obtain ⟨T,sub,clean,run⟩:=ih (j+1) (by omega) (by omega)
      exact backOne (walk ok pick legal j lt) sub clean run
  simpa only [G,avail,Nat.sub_zero] using go 0 (Nat.zero_le _)
end PEqualNP.Outside.L_meta_60597_aux

namespace PEqualNP.Outside.L_meta_60597_aux
def zone (g : Col w) (i : Fin w) : List (Col w) → Col w
  | [] => ~~~g
  | a::l => (if a[i.val] then a else ~~~a) &&& zone g i l

theorem zoneBits (g : Col w) (i j : Fin w) (S : List (Col w)) :
    (zone g i S)[j.val]=true ↔ g[j.val]=false ∧ ∀ a∈S,a[i.val]=a[j.val] := by
  induction S with
  | nil => simp [zone,BitVec.getElem_not]
  | cons a l ih =>
    rw [zone,BitVec.getElem_and,Bool.and_eq_true,ih]
    by_cases h:a[i.val]=true
    · simp [h];tauto
    · simp [h,BitVec.getElem_not];tauto

theorem zoneEmpty {g : Col w} {s : List (Col w)} (live : Live g k s.toFinset) (i : Fin w)
    (lit : g[i.val]=true) : zone g i s=0 := by
  apply BitVec.eq_of_getElem_eq;intro j hj
  rw [show (0 : Col w)[j]=false by simp]
  apply Bool.eq_false_iff.mpr
  intro bad;obtain ⟨dark,eq⟩:=(zoneBits g i ⟨j,hj⟩ s).mp bad
  have diff : g[i.val]≠g[j] := by rw [lit,dark];decide
  obtain ⟨a,mem,ne⟩:=distinguished live i ⟨j,hj⟩ diff
  exact ne (eq a (List.mem_toFinset.mp mem))

def lightOK (g : Col w) (pos : List (Fin w)) (s : List (Col w)) := pos.all (fun i => zone g i s==0)
theorem lightPass {g : Col w} {s : List (Col w)} (live : Live g k s.toFinset)
    (pos : List (Fin w)) (all : ∀ i∈pos,g[i.val]=true) : lightOK g pos s=true :=
  List.all_eq_true.mpr (fun i hi => beq_iff_eq.mpr (zoneEmpty live i (all i hi)))

def outputs (a b : Col w) : List (Col w) := if a=b then [~~~a] else [a &&& b,a ||| b]

theorem included {a b z : Col w} (ne : z≠a) (h : formed a b z) : z∈outputs a b := by
  by_cases eq:a=b
  · subst b;rcases h with h|h|⟨_,h⟩ <;> simp_all [outputs]
  · rcases h with h|h|⟨bad,_⟩ <;> simp_all [outputs]
def drops (a b : Col w) : List (Finset (Col w)) := [∅,{a},{b},{a,b}]
theorem dropIn {D : Finset (Col w)} (sub : D⊆{a,b}) : D∈drops a b := by
  have mem (x : Col w) (hx : x∈D) : x=a ∨ x=b := by simpa using sub hx
  by_cases ha:a∈D <;> by_cases hb:b∈D
  · have eq:D={a,b} := Finset.Subset.antisymm sub (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    simp [drops,eq]
  · have eq:D={a} := by
      ext x;rw [Finset.mem_singleton]
      exact ⟨fun h => (mem x h).resolve_right (fun e => hb (e ▸ h)),fun e => e ▸ ha⟩
    simp [drops,eq]
  · have eq:D={b} := by
      ext x;rw [Finset.mem_singleton]
      exact ⟨fun h => (mem x h).resolve_left (fun e => ha (e ▸ h)),fun e => e ▸ hb⟩
    simp [drops,eq]
  · have eq:D=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr;intro x h
      rcases mem x h with e|e
      · exact ha (e ▸ h)
      · exact hb (e ▸ h)
    simp [drops,eq]
end PEqualNP.Outside.L_meta_60597_aux

namespace PEqualNP.Outside.L_meta_60597_aux
def after (s : List (Col w)) (z : Col w) (D : Finset (Col w)) := z::s.filter (fun x => decide (x∉D))
def pairOK (s : List (Col w)) (a b : Col w) (next : List (Col w) → Bool) :=
  decide (a.toNat≤b.toNat) && (outputs a b).any (fun z =>
    decide (z∉s ∧ z≠0 ∧ z ≠ ~~~0) && (drops a b).any (fun D => next (after s z D)))

def search (g : Col w) (pos : List (Fin w)) : Nat → List (Col w) → Bool
  | 0,s => s.contains g
  | k+1,s => decide (s.length ≤ k+2) && lightOK g pos s &&
      (search g pos k s || s.any (fun a => s.any (fun b => pairOK s a b (search g pos k))))

theorem afterSet (s : List (Col w)) (z) (D) : (after s z D).toFinset=insert z (s.toFinset\D) := by
  ext x;simp [after]
theorem afterSimple {s : List (Col w)} (h : s.Nodup) {z} (nz : z∉s) (D) : (after s z D).Nodup := by
  exact List.nodup_cons.mpr ⟨fun m => nz (List.mem_filter.mp m).1,h.filter _⟩

theorem pairFind {s : List (Col w)} {a b z} {D : Finset (Col w)} {next : List (Col w) → Bool}
    (ha : a∈s) (hb : b∈s) (form : formed a b z) (new : z∉s) (ac : active z)
    (sub : D ⊆ {a,b}) (yes : next (after s z D)=true) :
    (s.any (fun a => s.any (fun b => pairOK s a b next)))=true := by
  have aim (u v : Col w) (hu : u∈s) (hv : v∈s) (uv : u.toNat≤v.toNat) (spec : formed u v z) (d : D⊆{u,v}) :
      (s.any (fun a => s.any (fun b => pairOK s a b next)))=true := by
    apply List.any_eq_true.mpr
    refine ⟨u,hu,List.any_eq_true.mpr ⟨v,hv,?_⟩⟩
    rw [pairOK,Bool.and_eq_true]
    refine ⟨decide_eq_true uv,List.any_eq_true.mpr ⟨z,included (fun eq => new (eq ▸ hu)) spec,?_⟩⟩
    rw [Bool.and_eq_true];exact ⟨decide_eq_true ⟨new,ac⟩,List.any_eq_true.mpr ⟨D,dropIn d,yes⟩⟩
  rcases le_total a.toNat b.toNat with f|r
  · exact aim a b ha hb f form sub
  · apply aim b a hb ha r
    · rcases form with eq|eq|⟨same,eq⟩
      · exact Or.inl (eq.trans (BitVec.and_comm ..))
      · exact Or.inr (Or.inl (eq.trans (BitVec.or_comm ..)))
      · subst b;exact Or.inr (Or.inr ⟨rfl,eq⟩)
    · rwa [Finset.pair_comm]

theorem searchFind {g : Col w} (pos : List (Fin w)) (on : ∀ i∈pos,g[i.val]=true)
    {k A} (live : Live g k A) (s : List (Col w)) (same : A=s.toFinset) (nd : s.Nodup) :
    search g pos k s=true := by
  induction live generalizing s with
  | done => apply List.contains_iff_mem.mpr;apply List.mem_toFinset.mp;rw [←same];simp
  | @wait k S run ih =>
    have full := Live.wait run
    have small:=sizeLimit full;rw [same,List.toFinset_card_of_nodup nd] at small
    have light:=lightPass (same ▸ full) pos on
    simp only [search,decide_eq_true small,light,Bool.true_and]
    rw [Bool.or_eq_true];exact Or.inl (ih s same nd)
  | @step k S D a b z ha hb form new nz nt drops more ih =>
    have full:=Live.step ha hb form new nz nt drops more
    have small:=sizeLimit full;rw [same,List.toFinset_card_of_nodup nd] at small
    have light:=lightPass (same ▸ full) pos on
    simp only [search,decide_eq_true small,light,Bool.true_and]
    rw [Bool.or_eq_true];right
    subst S
    have isnew : z∉s := by simpa using new
    exact pairFind (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) form isnew ⟨nz,nt⟩ drops
      (ih (after s z D) (afterSet s z D).symm (afterSimple nd isnew D))
end PEqualNP.Outside.L_meta_60597_aux

namespace PEqualNP.Outside.L_meta_60597_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT.LinkN
def picks : Fin 21 → Nat := ![1, 3, 5, 9, 17, 33, 2, 6, 10, 18, 34, 4, 12, 20, 36, 8, 24, 40, 16, 48, 32]
def G : Col 21 := 4654
def ins : List (Col 21) := [63, 1986, 30852, 233736, 860688, 1721376]
def positives : List (Fin 21) := [1, 2, 3, 5, 9, 12]
theorem onBits : ∀ i∈positives,G[i.val]=true := by decide
theorem startEq : base picks 6={0,~~~0} ∪ ins.toFinset := by decide +kernel
theorem startND : ins.Nodup := by decide
theorem init {U : Finset (Col 21)} (sub : U⊆base picks 6) (clean : ∀ x∈U,active x) :
    ∃ s∈ins.sublists,s.toFinset=U ∧ s.Nodup := by
  let s:=ins.filter (fun x => decide (x∈U))
  refine ⟨s,List.mem_sublists.mpr (List.filter_sublist ..),?_,startND.filter _⟩
  ext x;simp only [s,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro h;have m:=sub h;rw [startEq] at m
  rcases Finset.mem_union.mp m with c|i
  · simp only [Finset.mem_insert,Finset.mem_singleton] at c
    exact (c.elim (clean x h).1 (clean x h).2).elim
  · exact List.mem_toFinset.mp i

theorem resultFrom (reject : ins.sublists.all (fun s => !search G positives 7 s)=true) :
    ¬ (∃ C : Circuit, FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 6, C.eval
      (List.ofFn (fun k : Fin 6 => decide (k=i ∨ k=j)))=(33838 : Nat).testBit (6*min i.val j.val+max i.val j.val)) := by
  rintro ⟨C,fan,budget,spec⟩
  let g (r : Nat) := positives.any (fun i => picks i=r)
  let R (r : Nat) := ∃ t,picks t=r
  have witness : ∀ t : Fin 21,∃ i j : Fin 6,xr 6 (picks t) =
      List.ofFn (fun k : Fin 6 => decide (k=i ∨ k=j)) ∧
      (33838 : Nat).testBit (6*min i.val j.val+max i.val j.val)=g (picks t) := by decide +kernel
  have model:=valid_ofCirc 6 7 g R C fan budget (by
    rintro r ⟨t,rfl⟩;obtain ⟨i,j,e,v⟩:=witness t;rw [e,spec,v])
  have val : table (fun i => g (picks i))=G := by decide +kernel
  have ac : active G := by unfold active;decide
  obtain ⟨U,sub,clean,live⟩:=rewind model picks (fun i => ⟨i,rfl⟩) (val ▸ ac)
  rw [val] at live
  obtain ⟨s,hs,eq,nd⟩:=init sub clean
  have a:=searchFind positives onBits live s eq.symm nd
  have b:=List.all_eq_true.mp reject s hs
  simp [a] at b
end PEqualNP.Outside.L_meta_60597_aux

namespace PEqualNP.Outside.L_meta_60597_aux
def moves (s : List (Col w)) := s :: s.flatMap (fun a => s.flatMap (fun b =>
  if a.toNat≤b.toNat then (outputs a b).flatMap (fun z =>
    if z∉s ∧ z≠0 ∧ z ≠ ~~~0 then (drops a b).map (after s z) else []) else []))
def possible (g : Col w) (pos : List (Fin w)) (k : Nat) (s : List (Col w)) :=
  decide (s.length≤k+1) && lightOK g pos s
def frontier (g : Col w) (pos : List (Fin w)) (k : Nat) (s : List (Col w)) :=
  (moves s).filter (possible g pos (k+1))
theorem pairMove {s : List (Col w)} {a b} (ha : a∈s) (hb : b∈s)
    {next : List (Col w) → Bool} (h : pairOK s a b next=true) : ∃ t∈moves s,next t=true := by
  rw [pairOK,Bool.and_eq_true] at h
  rcases h with ⟨le,h⟩
  obtain ⟨z,hz,h⟩:=List.any_eq_true.mp h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨valid,h⟩
  obtain ⟨d,hd,ok⟩:=List.any_eq_true.mp h
  refine ⟨after s z d,List.mem_cons_of_mem _ ?_,ok⟩
  apply List.mem_flatMap.mpr; refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  rw [ite_eq_left (of_decide_eq_true le)]
  apply List.mem_flatMap.mpr; refine ⟨z,hz,?_⟩
  rw [ite_eq_left (of_decide_eq_true valid)]
  exact List.mem_map_of_mem hd
theorem branches {g : Col w} {pos : List (Fin w)} {k : Nat} {s : List (Col w)}
    (hs : (frontier g pos k s).all (fun t => !search g pos (k+1) t)=true) :
    search g pos (k+2) s=false := by
  apply Bool.eq_false_iff.mpr;intro ok
  rw [search,Bool.and_eq_true] at ok
  obtain ⟨_,y⟩:=ok
  have path : ∃ t∈moves s,search g pos (k+1) t=true := by
    rw [Bool.or_eq_true] at y
    rcases y with z|z
    · exact ⟨s,List.mem_cons_self,z⟩
    · obtain ⟨a,ha,z⟩:=List.any_eq_true.mp z
      obtain ⟨b,hb,z⟩:=List.any_eq_true.mp z
      exact pairMove ha hb z
  obtain ⟨t,ht,run⟩:=path
  have r:=run
  rw [search,Bool.and_eq_true] at r
  have poss : possible g pos (k+1) t=true := r.1
  have no:=List.all_eq_true.mp hs t (List.mem_filter.mpr ⟨ht,poss⟩)
  simp [run] at no
end PEqualNP.Outside.L_meta_60597_aux

namespace PEqualNP.Outside.L_meta_60597_aux
set_option maxHeartbeats 4000000 in
theorem node0 : search G positives 5 [63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1 : search G positives 5 [2097088,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node2 : search G positives 5 [860735,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node3 : search G positives 5 [860735,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node4 : search G positives 5 [32,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node5 : search G positives 5 [2095165,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node6 : search G positives 5 [32710,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node7 : search G positives 5 [32710,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node8 : search G positives 5 [235466,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node9 : search G positives 5 [235466,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node10 : search G positives 5 [512,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node11 : search G positives 5 [1722338,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node12 : search G positives 5 [1722338,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node13 : search G positives 5 [2066299,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node14 : search G positives 5 [883348,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node15 : search G positives 5 [883348,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node16 : search G positives 5 [1735844,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node17 : search G positives 5 [1735844,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node18 : search G positives 5 [1863415,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node19 : search G positives 5 [1028888,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node20 : search G positives 5 [1028888,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node21 : search G positives 5 [1824040,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node22 : search G positives 5 [1824040,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node23 : search G positives 5 [1236463,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node24 : search G positives 5 [2057776,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node25 : search G positives 5 [2057776,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node26 : search G positives 5 [375775,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node27 : search G positives 6 [63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [63,1986,30852,233736,860688,1721376] = [[63,1986,30852,233736,860688,1721376],[2097088,1986,30852,233736,860688,1721376],[2097088,1986,30852,233736,860688,1721376],[2097088,1986,30852,233736,860688,1721376],[860735,1986,30852,233736,860688,1721376],[860735,63,1986,30852,233736,1721376],[32,63,1986,30852,233736,860688],[2095165,63,30852,233736,860688,1721376],[2095165,63,30852,233736,860688,1721376],[2095165,63,30852,233736,860688,1721376],[32710,63,30852,233736,860688,1721376],[32710,63,1986,233736,860688,1721376],[235466,63,30852,233736,860688,1721376],[235466,63,1986,30852,860688,1721376],[512,63,1986,30852,233736,1721376],[1722338,63,30852,233736,860688,1721376],[1722338,63,1986,30852,233736,860688],[2066299,63,1986,233736,860688,1721376],[2066299,63,1986,233736,860688,1721376],[2066299,63,1986,233736,860688,1721376],[883348,63,1986,233736,860688,1721376],[883348,63,1986,30852,233736,1721376],[1735844,63,1986,233736,860688,1721376],[1735844,63,1986,30852,233736,860688],[1863415,63,1986,30852,860688,1721376],[1863415,63,1986,30852,860688,1721376],[1863415,63,1986,30852,860688,1721376],[1028888,63,1986,30852,860688,1721376],[1028888,63,1986,30852,233736,1721376],[1824040,63,1986,30852,860688,1721376],[1824040,63,1986,30852,233736,860688],[1236463,63,1986,30852,233736,1721376],[1236463,63,1986,30852,233736,1721376],[1236463,63,1986,30852,233736,1721376],[2057776,63,1986,30852,233736,1721376],[2057776,63,1986,30852,233736,860688],[375775,63,1986,30852,233736,860688],[375775,63,1986,30852,233736,860688],[375775,63,1986,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node0,node1,node2,node3,node4,node5,node6,node7,node8,node9,node10,node11,node12,node13,node14,node15,node16,node17,node18,node19,node20,node21,node22,node23,node24,node25,node26]
set_option maxHeartbeats 4000000 in
theorem node28 : search G positives 6 [2097088,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node29 : search G positives 5 [2095165,2097088,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node30 : search G positives 5 [32710,2097088,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node31 : search G positives 5 [32710,2097088,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node32 : search G positives 5 [235466,2097088,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node33 : search G positives 5 [235466,2097088,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node34 : search G positives 5 [512,2097088,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node35 : search G positives 5 [1722338,2097088,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node36 : search G positives 5 [1722338,2097088,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node37 : search G positives 5 [2066299,2097088,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node38 : search G positives 5 [883348,2097088,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node39 : search G positives 5 [883348,2097088,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node40 : search G positives 5 [1735844,2097088,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node41 : search G positives 5 [1735844,2097088,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node42 : search G positives 5 [1863415,2097088,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node43 : search G positives 5 [1028888,2097088,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node44 : search G positives 5 [1028888,2097088,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node45 : search G positives 5 [1824040,2097088,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node46 : search G positives 5 [1824040,2097088,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node47 : search G positives 5 [860672,2097088,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node48 : search G positives 5 [2097104,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node49 : search G positives 5 [1236463,2097088,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node50 : search G positives 5 [2057776,2097088,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node51 : search G positives 5 [2057776,2097088,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node52 : search G positives 5 [2097120,2097088,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node53 : search G positives 5 [375775,2097088,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node54 : search G positives 6 [2097088,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [2097088,1986,30852,233736,860688,1721376] = [[2097088,1986,30852,233736,860688,1721376],[63,1986,30852,233736,860688,1721376],[63,1986,30852,233736,860688,1721376],[63,1986,30852,233736,860688,1721376],[2095165,2097088,30852,233736,860688,1721376],[2095165,2097088,30852,233736,860688,1721376],[2095165,2097088,30852,233736,860688,1721376],[32710,2097088,30852,233736,860688,1721376],[32710,2097088,1986,233736,860688,1721376],[235466,2097088,30852,233736,860688,1721376],[235466,2097088,1986,30852,860688,1721376],[512,2097088,1986,30852,233736,1721376],[1722338,2097088,30852,233736,860688,1721376],[1722338,2097088,1986,30852,233736,860688],[2066299,2097088,1986,233736,860688,1721376],[2066299,2097088,1986,233736,860688,1721376],[2066299,2097088,1986,233736,860688,1721376],[883348,2097088,1986,233736,860688,1721376],[883348,2097088,1986,30852,233736,1721376],[1735844,2097088,1986,233736,860688,1721376],[1735844,2097088,1986,30852,233736,860688],[1863415,2097088,1986,30852,860688,1721376],[1863415,2097088,1986,30852,860688,1721376],[1863415,2097088,1986,30852,860688,1721376],[1028888,2097088,1986,30852,860688,1721376],[1028888,2097088,1986,30852,233736,1721376],[1824040,2097088,1986,30852,860688,1721376],[1824040,2097088,1986,30852,233736,860688],[860672,2097088,1986,30852,233736,1721376],[2097104,1986,30852,233736,860688,1721376],[1236463,2097088,1986,30852,233736,1721376],[1236463,2097088,1986,30852,233736,1721376],[1236463,2097088,1986,30852,233736,1721376],[2057776,2097088,1986,30852,233736,1721376],[2057776,2097088,1986,30852,233736,860688],[2097120,2097088,1986,30852,233736,860688],[375775,2097088,1986,30852,233736,860688],[375775,2097088,1986,30852,233736,860688],[375775,2097088,1986,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node1,node0,node29,node30,node31,node32,node33,node34,node35,node36,node37,node38,node39,node40,node41,node42,node43,node44,node45,node46,node47,node48,node49,node50,node51,node52,node53]
set_option maxHeartbeats 4000000 in
theorem node55 : search G positives 5 [30854,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node56 : search G positives 5 [233738,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node57 : search G positives 5 [860690,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node58 : search G positives 5 [1721378,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node59 : search G positives 5 [512,2,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node60 : search G positives 6 [2,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [2,63,1986,30852,233736,860688,1721376] = [[30854,63,1986,233736,860688,1721376],[233738,63,1986,30852,860688,1721376],[860690,63,1986,30852,233736,1721376],[1721378,63,1986,30852,233736,860688],[512,2,63,30852,233736,1721376]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node55,node56,node57,node58,node59]
set_option maxHeartbeats 4000000 in
theorem node61 : search G positives 5 [528,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node62 : search G positives 5 [1056,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node63 : search G positives 5 [860735,2047,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node64 : search G positives 5 [32710,2047,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node65 : search G positives 5 [235466,2047,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node66 : search G positives 5 [1722338,2047,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node67 : search G positives 6 [2047,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [2047,63,1986,30852,233736,860688,1721376] = [[528,63,1986,30852,233736,1721376],[1056,63,1986,30852,233736,860688],[860735,2047,1986,30852,233736,1721376],[32710,2047,63,233736,860688,1721376],[235466,2047,63,30852,860688,1721376],[1722338,2047,63,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node61,node62,node63,node64,node65,node66]
set_option maxHeartbeats 4000000 in
theorem node68 : search G positives 6 [4,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node69 : search G positives 5 [4104,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node70 : search G positives 5 [883391,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node71 : search G positives 5 [16416,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node72 : search G positives 5 [32710,30911,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node73 : search G positives 5 [1735844,30911,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node74 : search G positives 6 [30911,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [30911,63,1986,30852,233736,860688,1721376] = [[4104,63,1986,30852,860688,1721376],[883391,63,1986,30852,233736,1721376],[16416,63,1986,30852,233736,860688],[32710,30911,63,233736,860688,1721376],[1735844,30911,63,1986,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node69,node70,node71,node72,node73]
set_option maxHeartbeats 4000000 in
theorem node75 : search G positives 6 [8,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node76 : search G positives 5 [1028927,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node77 : search G positives 5 [131104,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node78 : search G positives 5 [235466,233791,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node79 : search G positives 5 [4100,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node80 : search G positives 5 [1824040,233791,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node81 : search G positives 6 [233791,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [233791,63,1986,30852,233736,860688,1721376] = [[1028927,63,1986,30852,233736,1721376],[131104,63,1986,30852,233736,860688],[235466,233791,63,30852,860688,1721376],[4100,63,1986,233736,860688,1721376],[1824040,233791,63,1986,30852,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node76,node77,node78,node79,node80]
set_option maxHeartbeats 4000000 in
theorem node82 : search G positives 6 [16,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node83 : search G positives 6 [860735,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node84 : search G positives 5 [1236416,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node85 : search G positives 5 [524320,860735,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node86 : search G positives 5 [514,860735,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node87 : search G positives 5 [2095165,860735,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node88 : search G positives 5 [32710,860735,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node89 : search G positives 5 [32710,860735,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node90 : search G positives 5 [235466,860735,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node91 : search G positives 5 [235466,860735,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node92 : search G positives 5 [862162,860735,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node93 : search G positives 5 [1722338,860735,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node94 : search G positives 5 [1722338,860735,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node95 : search G positives 5 [2066299,860735,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node96 : search G positives 5 [883348,860735,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node97 : search G positives 5 [1735844,860735,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node98 : search G positives 5 [1735844,860735,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node99 : search G positives 5 [1863415,860735,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node100 : search G positives 5 [1028888,860735,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node101 : search G positives 5 [1824040,860735,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node102 : search G positives 5 [1824040,860735,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node103 : search G positives 5 [1236463,860735,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node104 : search G positives 5 [2057776,860735,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node105 : search G positives 5 [375775,860735,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node106 : search G positives 6 [860735,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [860735,1986,30852,233736,860688,1721376] = [[860735,1986,30852,233736,860688,1721376],[1236416,1986,30852,233736,860688,1721376],[1236416,1986,30852,233736,860688,1721376],[1236416,1986,30852,233736,860688,1721376],[524320,860735,1986,30852,233736,860688],[514,860735,30852,233736,860688,1721376],[2095165,860735,30852,233736,860688,1721376],[2095165,860735,30852,233736,860688,1721376],[2095165,860735,30852,233736,860688,1721376],[32710,860735,30852,233736,860688,1721376],[32710,860735,1986,233736,860688,1721376],[235466,860735,30852,233736,860688,1721376],[235466,860735,1986,30852,860688,1721376],[862162,860735,1986,30852,233736,1721376],[1722338,860735,30852,233736,860688,1721376],[1722338,860735,1986,30852,233736,860688],[2066299,860735,1986,233736,860688,1721376],[2066299,860735,1986,233736,860688,1721376],[2066299,860735,1986,233736,860688,1721376],[883348,860735,1986,233736,860688,1721376],[1735844,860735,1986,233736,860688,1721376],[1735844,860735,1986,30852,233736,860688],[1863415,860735,1986,30852,860688,1721376],[1863415,860735,1986,30852,860688,1721376],[1863415,860735,1986,30852,860688,1721376],[1028888,860735,1986,30852,860688,1721376],[1824040,860735,1986,30852,860688,1721376],[1824040,860735,1986,30852,233736,860688],[1236463,860735,1986,30852,233736,1721376],[1236463,860735,1986,30852,233736,1721376],[1236463,860735,1986,30852,233736,1721376],[2057776,860735,1986,30852,233736,860688],[375775,860735,1986,30852,233736,860688],[375775,860735,1986,30852,233736,860688],[375775,860735,1986,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node2,node84,node85,node86,node87,node88,node89,node90,node91,node92,node93,node94,node95,node96,node97,node98,node99,node100,node101,node102,node103,node104,node105]
set_option maxHeartbeats 4000000 in
theorem node107 : search G positives 5 [1236416,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node108 : search G positives 5 [524320,860735,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node109 : search G positives 5 [2057791,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node110 : search G positives 5 [2097088,860735,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node111 : search G positives 5 [2047,860735,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node112 : search G positives 5 [32,860735,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node113 : search G positives 5 [514,860735,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node114 : search G positives 5 [514,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node115 : search G positives 4 [514,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node116 : search G positives 4 [2096637,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node117 : search G positives 4 [31366,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node118 : search G positives 4 [31366,514,63,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node119 : search G positives 4 [234250,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node120 : search G positives 4 [234250,514,63,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node121 : search G positives 4 [1721890,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node122 : search G positives 4 [1721890,514,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node123 : search G positives 4 [575,514,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node124 : search G positives 4 [2097088,514,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node125 : search G positives 4 [32,514,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node126 : search G positives 4 [2066299,514,63,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node127 : search G positives 4 [1735844,514,63,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node128 : search G positives 4 [1735844,514,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node129 : search G positives 4 [1863415,514,63,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node130 : search G positives 4 [1824040,514,63,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node131 : search G positives 4 [1824040,514,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node132 : search G positives 4 [375775,514,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node133 : search G positives 5 [514,63,30852,233736,1721376]=false := by
  apply branches
  have cut : frontier G positives 3 [514,63,30852,233736,1721376] = [[514,63,30852,233736,1721376],[2096637,63,30852,233736,1721376],[2096637,63,30852,233736,1721376],[2096637,63,30852,233736,1721376],[31366,63,30852,233736,1721376],[31366,514,63,233736,1721376],[234250,63,30852,233736,1721376],[234250,514,63,30852,1721376],[1721890,63,30852,233736,1721376],[1721890,514,63,30852,233736],[575,514,30852,233736,1721376],[2097088,514,30852,233736,1721376],[2097088,514,30852,233736,1721376],[2097088,514,30852,233736,1721376],[32,514,63,30852,233736],[2066299,514,63,233736,1721376],[2066299,514,63,233736,1721376],[2066299,514,63,233736,1721376],[1735844,514,63,233736,1721376],[1735844,514,63,30852,233736],[1863415,514,63,30852,1721376],[1863415,514,63,30852,1721376],[1863415,514,63,30852,1721376],[1824040,514,63,30852,1721376],[1824040,514,63,30852,233736],[375775,514,63,30852,233736],[375775,514,63,30852,233736],[375775,514,63,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node115,node116,node117,node118,node119,node120,node121,node122,node123,node124,node125,node126,node127,node128,node129,node130,node131,node132]
set_option maxHeartbeats 4000000 in
theorem node134 : search G positives 5 [2095165,860735,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node135 : search G positives 5 [32710,860735,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node136 : search G positives 5 [32710,860735,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node137 : search G positives 5 [235466,860735,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node138 : search G positives 5 [235466,860735,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node139 : search G positives 5 [1722338,860735,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node140 : search G positives 5 [1722338,860735,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node141 : search G positives 5 [2066299,860735,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node142 : search G positives 5 [1735844,860735,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node143 : search G positives 5 [1735844,860735,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node144 : search G positives 5 [1863415,860735,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node145 : search G positives 5 [1824040,860735,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node146 : search G positives 5 [1824040,860735,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node147 : search G positives 5 [375775,860735,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node148 : search G positives 6 [860735,63,1986,30852,233736,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [860735,63,1986,30852,233736,1721376] = [[860735,63,1986,30852,233736,1721376],[1236416,63,1986,30852,233736,1721376],[1236416,63,1986,30852,233736,1721376],[1236416,63,1986,30852,233736,1721376],[524320,860735,63,1986,30852,233736],[2057791,63,1986,30852,233736,1721376],[2097088,860735,1986,30852,233736,1721376],[2097088,860735,1986,30852,233736,1721376],[2097088,860735,1986,30852,233736,1721376],[2047,860735,1986,30852,233736,1721376],[32,860735,63,1986,30852,233736],[514,860735,63,30852,233736,1721376],[514,63,1986,30852,233736,1721376],[514,63,30852,233736,1721376],[2095165,860735,63,30852,233736,1721376],[2095165,860735,63,30852,233736,1721376],[2095165,860735,63,30852,233736,1721376],[32710,860735,63,30852,233736,1721376],[32710,860735,63,1986,233736,1721376],[235466,860735,63,30852,233736,1721376],[235466,860735,63,1986,30852,1721376],[1722338,860735,63,30852,233736,1721376],[1722338,860735,63,1986,30852,233736],[883391,63,1986,30852,233736,1721376],[2066299,860735,63,1986,233736,1721376],[2066299,860735,63,1986,233736,1721376],[2066299,860735,63,1986,233736,1721376],[1735844,860735,63,1986,233736,1721376],[1735844,860735,63,1986,30852,233736],[1028927,63,1986,30852,233736,1721376],[1863415,860735,63,1986,30852,1721376],[1863415,860735,63,1986,30852,1721376],[1863415,860735,63,1986,30852,1721376],[1824040,860735,63,1986,30852,1721376],[1824040,860735,63,1986,30852,233736],[375775,860735,63,1986,30852,233736],[375775,860735,63,1986,30852,233736],[375775,860735,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node3,node107,node108,node109,node110,node111,node112,node113,node114,node133,node134,node135,node136,node137,node138,node139,node140,node70,node141,node142,node143,node76,node144,node145,node146,node147]
set_option maxHeartbeats 4000000 in
theorem node149 : search G positives 6 [32,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node150 : search G positives 5 [2097119,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node151 : search G positives 5 [2018,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node152 : search G positives 5 [2018,32,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node153 : search G positives 4 [2018,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node154 : search G positives 4 [2095133,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node155 : search G positives 4 [32742,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node156 : search G positives 4 [32742,2018,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node157 : search G positives 4 [235498,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node158 : search G positives 4 [235498,2018,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node159 : search G positives 4 [512,2018,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node160 : search G positives 4 [2097088,2018,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node161 : search G positives 4 [860735,2018,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node162 : search G positives 4 [860735,2018,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node163 : search G positives 4 [2066299,2018,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node164 : search G positives 4 [883348,2018,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node165 : search G positives 4 [883348,2018,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node166 : search G positives 4 [1863415,2018,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node167 : search G positives 4 [1028888,2018,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node168 : search G positives 4 [1028888,2018,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node169 : search G positives 4 [1236463,2018,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node170 : search G positives 5 [2018,63,30852,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [2018,63,30852,233736,860688] = [[2018,63,30852,233736,860688],[2095133,63,30852,233736,860688],[2095133,63,30852,233736,860688],[2095133,63,30852,233736,860688],[32742,63,30852,233736,860688],[32742,2018,63,233736,860688],[235498,63,30852,233736,860688],[235498,2018,63,30852,860688],[512,2018,63,30852,233736],[2097088,2018,30852,233736,860688],[2097088,2018,30852,233736,860688],[2097088,2018,30852,233736,860688],[860735,2018,30852,233736,860688],[860735,2018,63,30852,233736],[2066299,2018,63,233736,860688],[2066299,2018,63,233736,860688],[2066299,2018,63,233736,860688],[883348,2018,63,233736,860688],[883348,2018,63,30852,233736],[1863415,2018,63,30852,860688],[1863415,2018,63,30852,860688],[1863415,2018,63,30852,860688],[1028888,2018,63,30852,860688],[1028888,2018,63,30852,233736],[1236463,2018,63,30852,233736],[1236463,2018,63,30852,233736],[1236463,2018,63,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node153,node154,node155,node156,node157,node158,node159,node160,node161,node162,node163,node164,node165,node166,node167,node168,node169]
set_option maxHeartbeats 4000000 in
theorem node171 : search G positives 5 [30884,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node172 : search G positives 5 [30884,32,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node173 : search G positives 4 [30884,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node174 : search G positives 4 [2066267,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node175 : search G positives 4 [883380,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node176 : search G positives 4 [883380,30884,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node177 : search G positives 4 [2097088,30884,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node178 : search G positives 4 [860735,30884,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node179 : search G positives 4 [860735,30884,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node180 : search G positives 4 [32742,30884,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node181 : search G positives 4 [32742,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node182 : search G positives 4 [2095165,30884,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node183 : search G positives 4 [235466,30884,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node184 : search G positives 4 [235466,30884,63,1986,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node185 : search G positives 4 [512,30884,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node186 : search G positives 4 [1863415,30884,63,1986,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node187 : search G positives 4 [1028888,30884,63,1986,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node188 : search G positives 4 [1028888,30884,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node189 : search G positives 4 [1236463,30884,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node190 : search G positives 5 [30884,63,1986,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [30884,63,1986,233736,860688] = [[30884,63,1986,233736,860688],[2066267,63,1986,233736,860688],[2066267,63,1986,233736,860688],[2066267,63,1986,233736,860688],[883380,63,1986,233736,860688],[883380,30884,63,1986,233736],[2097088,30884,1986,233736,860688],[2097088,30884,1986,233736,860688],[2097088,30884,1986,233736,860688],[860735,30884,1986,233736,860688],[860735,30884,63,1986,233736],[32742,30884,63,233736,860688],[32742,63,1986,233736,860688],[2095165,30884,63,233736,860688],[2095165,30884,63,233736,860688],[2095165,30884,63,233736,860688],[235466,30884,63,233736,860688],[235466,30884,63,1986,860688],[512,30884,63,1986,233736],[1863415,30884,63,1986,860688],[1863415,30884,63,1986,860688],[1863415,30884,63,1986,860688],[1028888,30884,63,1986,860688],[1028888,30884,63,1986,233736],[1236463,30884,63,1986,233736],[1236463,30884,63,1986,233736],[1236463,30884,63,1986,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node173,node174,node175,node176,node177,node178,node179,node180,node181,node182,node183,node184,node185,node186,node187,node188,node189]
set_option maxHeartbeats 4000000 in
theorem node191 : search G positives 5 [233768,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node192 : search G positives 5 [233768,32,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node193 : search G positives 4 [233768,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node194 : search G positives 4 [1863383,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node195 : search G positives 4 [1028920,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node196 : search G positives 4 [1028920,233768,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node197 : search G positives 4 [2097088,233768,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node198 : search G positives 4 [860735,233768,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node199 : search G positives 4 [860735,233768,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node200 : search G positives 4 [235498,233768,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node201 : search G positives 4 [235498,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node202 : search G positives 4 [2095165,233768,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node203 : search G positives 4 [32710,233768,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node204 : search G positives 4 [32710,233768,63,1986,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node205 : search G positives 4 [512,233768,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node206 : search G positives 4 [2066299,233768,63,1986,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node207 : search G positives 4 [883348,233768,63,1986,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node208 : search G positives 4 [883348,233768,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node209 : search G positives 4 [1236463,233768,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node210 : search G positives 5 [233768,63,1986,30852,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [233768,63,1986,30852,860688] = [[233768,63,1986,30852,860688],[1863383,63,1986,30852,860688],[1863383,63,1986,30852,860688],[1863383,63,1986,30852,860688],[1028920,63,1986,30852,860688],[1028920,233768,63,1986,30852],[2097088,233768,1986,30852,860688],[2097088,233768,1986,30852,860688],[2097088,233768,1986,30852,860688],[860735,233768,1986,30852,860688],[860735,233768,63,1986,30852],[235498,233768,63,30852,860688],[235498,63,1986,30852,860688],[2095165,233768,63,30852,860688],[2095165,233768,63,30852,860688],[2095165,233768,63,30852,860688],[32710,233768,63,30852,860688],[32710,233768,63,1986,860688],[512,233768,63,1986,30852],[2066299,233768,63,1986,860688],[2066299,233768,63,1986,860688],[2066299,233768,63,1986,860688],[883348,233768,63,1986,860688],[883348,233768,63,1986,30852],[1236463,233768,63,1986,30852],[1236463,233768,63,1986,30852],[1236463,233768,63,1986,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node193,node194,node195,node196,node197,node198,node199,node200,node201,node202,node203,node204,node205,node206,node207,node208,node209]
set_option maxHeartbeats 4000000 in
theorem node211 : search G positives 5 [860720,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node212 : search G positives 5 [860720,32,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node213 : search G positives 5 [2097088,32,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node214 : search G positives 5 [860735,32,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node215 : search G positives 5 [860735,32,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node216 : search G positives 5 [2095165,32,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node217 : search G positives 5 [32710,32,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node218 : search G positives 5 [32710,32,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node219 : search G positives 5 [235466,32,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node220 : search G positives 5 [235466,32,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node221 : search G positives 5 [512,32,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node222 : search G positives 5 [2066299,32,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node223 : search G positives 5 [883348,32,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node224 : search G positives 5 [883348,32,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node225 : search G positives 5 [1863415,32,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node226 : search G positives 5 [1028888,32,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node227 : search G positives 5 [1028888,32,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node228 : search G positives 5 [1236463,32,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node229 : search G positives 6 [32,63,1986,30852,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 4 [32,63,1986,30852,233736,860688] = [[32,63,1986,30852,233736,860688],[2097119,63,1986,30852,233736,860688],[2097119,63,1986,30852,233736,860688],[2097119,63,1986,30852,233736,860688],[2018,63,1986,30852,233736,860688],[2018,32,63,30852,233736,860688],[2018,63,30852,233736,860688],[30884,63,1986,30852,233736,860688],[30884,32,63,1986,233736,860688],[30884,63,1986,233736,860688],[233768,63,1986,30852,233736,860688],[233768,32,63,1986,30852,860688],[233768,63,1986,30852,860688],[860720,63,1986,30852,233736,860688],[860720,32,63,1986,30852,233736],[2097088,32,1986,30852,233736,860688],[2097088,32,1986,30852,233736,860688],[2097088,32,1986,30852,233736,860688],[860735,32,1986,30852,233736,860688],[860735,32,63,1986,30852,233736],[2095165,32,63,30852,233736,860688],[2095165,32,63,30852,233736,860688],[2095165,32,63,30852,233736,860688],[32710,32,63,30852,233736,860688],[32710,32,63,1986,233736,860688],[235466,32,63,30852,233736,860688],[235466,32,63,1986,30852,860688],[512,32,63,1986,30852,233736],[2066299,32,63,1986,233736,860688],[2066299,32,63,1986,233736,860688],[2066299,32,63,1986,233736,860688],[883348,32,63,1986,233736,860688],[883348,32,63,1986,30852,233736],[1863415,32,63,1986,30852,860688],[1863415,32,63,1986,30852,860688],[1863415,32,63,1986,30852,860688],[1028888,32,63,1986,30852,860688],[1028888,32,63,1986,30852,233736],[1236463,32,63,1986,30852,233736],[1236463,32,63,1986,30852,233736],[1236463,32,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node4,node150,node151,node152,node170,node171,node172,node190,node191,node192,node210,node211,node212,node213,node214,node215,node216,node217,node218,node219,node220,node221,node222,node223,node224,node225,node226,node227,node228]
set_option maxHeartbeats 4000000 in
theorem node230 : search G positives 6 [1721407,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node231 : search G positives 6 [2095165,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node232 : search G positives 5 [1986,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node233 : search G positives 5 [2097088,2095165,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node234 : search G positives 5 [860735,2095165,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node235 : search G positives 5 [860735,2095165,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node236 : search G positives 5 [32,2095165,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node237 : search G positives 5 [30724,2095165,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node238 : search G positives 5 [2095293,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node239 : search G positives 5 [2066299,2095165,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node240 : search G positives 5 [883348,2095165,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node241 : search G positives 5 [883348,2095165,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node242 : search G positives 5 [1735844,2095165,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node243 : search G positives 5 [1735844,2095165,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node244 : search G positives 5 [233480,2095165,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node245 : search G positives 5 [2095421,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node246 : search G positives 5 [1863415,2095165,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node247 : search G positives 5 [1028888,2095165,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node248 : search G positives 5 [1028888,2095165,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node249 : search G positives 5 [1824040,2095165,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node250 : search G positives 5 [1824040,2095165,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node251 : search G positives 5 [2095677,2095165,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node252 : search G positives 5 [1236463,2095165,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node253 : search G positives 5 [2057776,2095165,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node254 : search G positives 5 [2057776,2095165,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node255 : search G positives 5 [1720352,2095165,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node256 : search G positives 5 [2096189,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node257 : search G positives 5 [375775,2095165,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node258 : search G positives 6 [2095165,63,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [2095165,63,30852,233736,860688,1721376] = [[2095165,63,30852,233736,860688,1721376],[1986,63,30852,233736,860688,1721376],[1986,63,30852,233736,860688,1721376],[1986,63,30852,233736,860688,1721376],[2097088,2095165,30852,233736,860688,1721376],[2097088,2095165,30852,233736,860688,1721376],[2097088,2095165,30852,233736,860688,1721376],[860735,2095165,30852,233736,860688,1721376],[860735,2095165,63,30852,233736,1721376],[32,2095165,63,30852,233736,860688],[30724,2095165,63,233736,860688,1721376],[2095293,63,30852,233736,860688,1721376],[2066299,2095165,63,233736,860688,1721376],[2066299,2095165,63,233736,860688,1721376],[2066299,2095165,63,233736,860688,1721376],[883348,2095165,63,233736,860688,1721376],[883348,2095165,63,30852,233736,1721376],[1735844,2095165,63,233736,860688,1721376],[1735844,2095165,63,30852,233736,860688],[233480,2095165,63,30852,860688,1721376],[2095421,63,30852,233736,860688,1721376],[1863415,2095165,63,30852,860688,1721376],[1863415,2095165,63,30852,860688,1721376],[1863415,2095165,63,30852,860688,1721376],[1028888,2095165,63,30852,860688,1721376],[1028888,2095165,63,30852,233736,1721376],[1824040,2095165,63,30852,860688,1721376],[1824040,2095165,63,30852,233736,860688],[2095677,2095165,63,30852,233736,1721376],[1236463,2095165,63,30852,233736,1721376],[1236463,2095165,63,30852,233736,1721376],[1236463,2095165,63,30852,233736,1721376],[2057776,2095165,63,30852,233736,1721376],[2057776,2095165,63,30852,233736,860688],[1720352,2095165,63,30852,233736,860688],[2096189,63,30852,233736,860688,1721376],[375775,2095165,63,30852,233736,860688],[375775,2095165,63,30852,233736,860688],[375775,2095165,63,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node5,node232,node233,node234,node235,node236,node237,node238,node239,node240,node241,node242,node243,node244,node245,node246,node247,node248,node249,node250,node251,node252,node253,node254,node255,node256,node257]
set_option maxHeartbeats 4000000 in
theorem node259 : search G positives 6 [128,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node260 : search G positives 5 [8704,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node261 : search G positives 5 [1736678,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node262 : search G positives 5 [512,32710,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node263 : search G positives 5 [1722338,32710,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node264 : search G positives 5 [1735844,32710,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node265 : search G positives 6 [32710,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [32710,63,1986,30852,233736,860688,1721376] = [[8704,63,1986,30852,233736,1721376],[1736678,63,1986,30852,233736,860688],[512,32710,63,30852,233736,1721376],[1722338,32710,63,30852,233736,860688],[1735844,32710,63,1986,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node260,node261,node262,node263,node264]
set_option maxHeartbeats 4000000 in
theorem node266 : search G positives 5 [2064441,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node267 : search G positives 5 [262094,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node268 : search G positives 5 [8704,32710,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node269 : search G positives 5 [1736678,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node270 : search G positives 5 [1736678,32710,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node271 : search G positives 5 [2097088,32710,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node272 : search G positives 5 [30911,32710,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node273 : search G positives 5 [860735,32710,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node274 : search G positives 5 [860735,32710,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node275 : search G positives 5 [32,32710,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node276 : search G positives 5 [2066299,32710,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node277 : search G positives 5 [883348,32710,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node278 : search G positives 5 [1735844,32710,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node279 : search G positives 5 [1735844,32710,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node280 : search G positives 4 [1735844,32710,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node281 : search G positives 4 [361307,32710,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node282 : search G positives 4 [2064441,1735844,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node283 : search G positives 4 [8704,1735844,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node284 : search G positives 4 [2097088,1735844,32710,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node285 : search G positives 4 [860735,1735844,32710,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node286 : search G positives 4 [860735,1735844,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node287 : search G positives 4 [1863415,1735844,32710,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node288 : search G positives 4 [1028888,1735844,32710,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node289 : search G positives 4 [1028888,1735844,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node290 : search G positives 4 [2064052,1735844,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node291 : search G positives 4 [1236463,1735844,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node292 : search G positives 5 [1735844,32710,63,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [1735844,32710,63,233736,860688] = [[1735844,32710,63,233736,860688],[361307,32710,63,233736,860688],[361307,32710,63,233736,860688],[361307,32710,63,233736,860688],[2064441,1735844,63,233736,860688],[2064441,1735844,63,233736,860688],[2064441,1735844,63,233736,860688],[8704,1735844,32710,63,233736],[2097088,1735844,32710,233736,860688],[2097088,1735844,32710,233736,860688],[2097088,1735844,32710,233736,860688],[860735,1735844,32710,233736,860688],[860735,1735844,32710,63,233736],[1863415,1735844,32710,63,860688],[1863415,1735844,32710,63,860688],[1863415,1735844,32710,63,860688],[1028888,1735844,32710,63,860688],[1028888,1735844,32710,63,233736],[2064052,1735844,32710,63,233736],[1236463,1735844,32710,63,233736],[1236463,1735844,32710,63,233736],[1236463,1735844,32710,63,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node280,node281,node282,node283,node284,node285,node286,node287,node288,node289,node290,node291]
set_option maxHeartbeats 4000000 in
theorem node293 : search G positives 5 [1863415,32710,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node294 : search G positives 5 [1028888,32710,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node295 : search G positives 5 [1028888,32710,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node296 : search G positives 5 [1824040,32710,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node297 : search G positives 5 [1824040,32710,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node298 : search G positives 5 [1236463,32710,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node299 : search G positives 5 [2057776,32710,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node300 : search G positives 5 [2057776,32710,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node301 : search G positives 5 [375775,32710,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node302 : search G positives 6 [32710,63,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [32710,63,30852,233736,860688,1721376] = [[32710,63,30852,233736,860688,1721376],[2064441,63,30852,233736,860688,1721376],[2064441,63,30852,233736,860688,1721376],[2064441,63,30852,233736,860688,1721376],[262094,63,30852,233736,860688,1721376],[8704,32710,63,30852,233736,1721376],[1736678,63,30852,233736,860688,1721376],[1736678,32710,63,30852,233736,860688],[2097088,32710,30852,233736,860688,1721376],[2097088,32710,30852,233736,860688,1721376],[2097088,32710,30852,233736,860688,1721376],[30911,32710,63,233736,860688,1721376],[860735,32710,30852,233736,860688,1721376],[860735,32710,63,30852,233736,1721376],[32,32710,63,30852,233736,860688],[2066299,32710,63,233736,860688,1721376],[2066299,32710,63,233736,860688,1721376],[2066299,32710,63,233736,860688,1721376],[883348,32710,63,30852,233736,1721376],[1735844,32710,63,233736,860688,1721376],[1735844,32710,63,30852,233736,860688],[1735844,32710,63,233736,860688],[1863415,32710,63,30852,860688,1721376],[1863415,32710,63,30852,860688,1721376],[1863415,32710,63,30852,860688,1721376],[1028888,32710,63,30852,860688,1721376],[1028888,32710,63,30852,233736,1721376],[1824040,32710,63,30852,860688,1721376],[1824040,32710,63,30852,233736,860688],[1236463,32710,63,30852,233736,1721376],[1236463,32710,63,30852,233736,1721376],[1236463,32710,63,30852,233736,1721376],[2057776,32710,63,30852,233736,1721376],[2057776,32710,63,30852,233736,860688],[375775,32710,63,30852,233736,860688],[375775,32710,63,30852,233736,860688],[375775,32710,63,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node6,node266,node267,node268,node269,node270,node271,node272,node273,node274,node275,node276,node277,node278,node279,node292,node293,node294,node295,node296,node297,node298,node299,node300,node301]
set_option maxHeartbeats 4000000 in
theorem node303 : search G positives 5 [2064441,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node304 : search G positives 5 [8704,32710,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node305 : search G positives 5 [884694,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node306 : search G positives 5 [1736678,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node307 : search G positives 5 [1736678,32710,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node308 : search G positives 5 [2097088,32710,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node309 : search G positives 5 [2047,32710,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node310 : search G positives 5 [860735,32710,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node311 : search G positives 5 [860735,32710,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node312 : search G positives 5 [32,32710,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node313 : search G positives 5 [2095165,32710,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node314 : search G positives 5 [235466,32710,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node315 : search G positives 5 [512,32710,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node316 : search G positives 5 [1722338,32710,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node317 : search G positives 5 [1722338,32710,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node318 : search G positives 4 [1722338,32710,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node319 : search G positives 4 [374813,32710,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node320 : search G positives 4 [2064441,1722338,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node321 : search G positives 4 [8704,1722338,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node322 : search G positives 4 [2097088,1722338,32710,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node323 : search G positives 4 [860735,1722338,32710,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node324 : search G positives 4 [860735,1722338,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node325 : search G positives 4 [1824746,1722338,32710,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node326 : search G positives 4 [1863415,1722338,32710,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node327 : search G positives 4 [1028888,1722338,32710,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node328 : search G positives 4 [1028888,1722338,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node329 : search G positives 4 [524800,1722338,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node330 : search G positives 4 [1236463,1722338,32710,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node331 : search G positives 5 [1722338,32710,63,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [1722338,32710,63,233736,860688] = [[1722338,32710,63,233736,860688],[374813,32710,63,233736,860688],[374813,32710,63,233736,860688],[374813,32710,63,233736,860688],[2064441,1722338,63,233736,860688],[2064441,1722338,63,233736,860688],[2064441,1722338,63,233736,860688],[8704,1722338,32710,63,233736],[2097088,1722338,32710,233736,860688],[2097088,1722338,32710,233736,860688],[2097088,1722338,32710,233736,860688],[860735,1722338,32710,233736,860688],[860735,1722338,32710,63,233736],[1824746,1722338,32710,63,860688],[1863415,1722338,32710,63,860688],[1863415,1722338,32710,63,860688],[1863415,1722338,32710,63,860688],[1028888,1722338,32710,63,860688],[1028888,1722338,32710,63,233736],[524800,1722338,32710,63,233736],[1236463,1722338,32710,63,233736],[1236463,1722338,32710,63,233736],[1236463,1722338,32710,63,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node318,node319,node320,node321,node322,node323,node324,node325,node326,node327,node328,node329,node330]
set_option maxHeartbeats 4000000 in
theorem node332 : search G positives 5 [1863415,32710,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node333 : search G positives 5 [1028888,32710,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node334 : search G positives 5 [1028888,32710,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node335 : search G positives 5 [1824040,32710,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node336 : search G positives 5 [1824040,32710,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node337 : search G positives 5 [1236463,32710,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node338 : search G positives 5 [2057776,32710,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node339 : search G positives 5 [2057776,32710,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node340 : search G positives 5 [375775,32710,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node341 : search G positives 6 [32710,63,1986,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [32710,63,1986,233736,860688,1721376] = [[32710,63,1986,233736,860688,1721376],[2064441,63,1986,233736,860688,1721376],[2064441,63,1986,233736,860688,1721376],[2064441,63,1986,233736,860688,1721376],[8704,32710,63,1986,233736,1721376],[884694,63,1986,233736,860688,1721376],[1736678,63,1986,233736,860688,1721376],[1736678,32710,63,1986,233736,860688],[2097088,32710,1986,233736,860688,1721376],[2097088,32710,1986,233736,860688,1721376],[2097088,32710,1986,233736,860688,1721376],[2047,32710,63,233736,860688,1721376],[860735,32710,1986,233736,860688,1721376],[860735,32710,63,1986,233736,1721376],[32,32710,63,1986,233736,860688],[2095165,32710,63,233736,860688,1721376],[2095165,32710,63,233736,860688,1721376],[2095165,32710,63,233736,860688,1721376],[235466,32710,63,1986,860688,1721376],[512,32710,63,1986,233736,1721376],[1722338,32710,63,233736,860688,1721376],[1722338,32710,63,1986,233736,860688],[1722338,32710,63,233736,860688],[1863415,32710,63,1986,860688,1721376],[1863415,32710,63,1986,860688,1721376],[1863415,32710,63,1986,860688,1721376],[1028888,32710,63,1986,860688,1721376],[1028888,32710,63,1986,233736,1721376],[1824040,32710,63,1986,860688,1721376],[1824040,32710,63,1986,233736,860688],[1236463,32710,63,1986,233736,1721376],[1236463,32710,63,1986,233736,1721376],[1236463,32710,63,1986,233736,1721376],[2057776,32710,63,1986,233736,1721376],[2057776,32710,63,1986,233736,860688],[375775,32710,63,1986,233736,860688],[375775,32710,63,1986,233736,860688],[375775,32710,63,1986,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node7,node303,node304,node305,node306,node307,node308,node309,node310,node311,node312,node313,node314,node315,node316,node317,node331,node332,node333,node334,node335,node336,node337,node338,node339,node340]
set_option maxHeartbeats 4000000 in
theorem node342 : search G positives 6 [256,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node343 : search G positives 5 [66048,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node344 : search G positives 5 [1824746,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node345 : search G positives 5 [512,235466,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node346 : search G positives 5 [1722338,235466,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node347 : search G positives 5 [1824040,235466,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node348 : search G positives 6 [235466,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [235466,63,1986,30852,233736,860688,1721376] = [[66048,63,1986,30852,233736,1721376],[1824746,63,1986,30852,233736,860688],[512,235466,63,30852,233736,1721376],[1722338,235466,63,30852,233736,860688],[1824040,235466,63,1986,30852,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node343,node344,node345,node346,node347]
set_option maxHeartbeats 4000000 in
theorem node349 : search G positives 5 [1861685,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node350 : search G positives 5 [66048,235466,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node351 : search G positives 5 [1824746,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node352 : search G positives 5 [1824746,235466,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node353 : search G positives 5 [2097088,235466,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node354 : search G positives 5 [233791,235466,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node355 : search G positives 5 [860735,235466,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node356 : search G positives 5 [860735,235466,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node357 : search G positives 5 [32,235466,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node358 : search G positives 5 [2066299,235466,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node359 : search G positives 5 [883348,235466,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node360 : search G positives 5 [883348,235466,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node361 : search G positives 5 [1735844,235466,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node362 : search G positives 5 [1735844,235466,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node363 : search G positives 5 [1863415,235466,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node364 : search G positives 5 [1028888,235466,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node365 : search G positives 5 [1824040,235466,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node366 : search G positives 5 [1824040,235466,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node367 : search G positives 4 [1824040,235466,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node368 : search G positives 4 [273111,235466,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node369 : search G positives 4 [1861685,1824040,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node370 : search G positives 4 [66048,1824040,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node371 : search G positives 4 [2097088,1824040,235466,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node372 : search G positives 4 [860735,1824040,235466,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node373 : search G positives 4 [860735,1824040,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node374 : search G positives 4 [2066299,1824040,235466,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node375 : search G positives 4 [883348,1824040,235466,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node376 : search G positives 4 [883348,1824040,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node377 : search G positives 4 [2094904,1824040,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node378 : search G positives 4 [1236463,1824040,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node379 : search G positives 5 [1824040,235466,63,30852,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [1824040,235466,63,30852,860688] = [[1824040,235466,63,30852,860688],[273111,235466,63,30852,860688],[273111,235466,63,30852,860688],[273111,235466,63,30852,860688],[1861685,1824040,63,30852,860688],[1861685,1824040,63,30852,860688],[1861685,1824040,63,30852,860688],[66048,1824040,235466,63,30852],[2097088,1824040,235466,30852,860688],[2097088,1824040,235466,30852,860688],[2097088,1824040,235466,30852,860688],[860735,1824040,235466,30852,860688],[860735,1824040,235466,63,30852],[2066299,1824040,235466,63,860688],[2066299,1824040,235466,63,860688],[2066299,1824040,235466,63,860688],[883348,1824040,235466,63,860688],[883348,1824040,235466,63,30852],[2094904,1824040,235466,63,30852],[1236463,1824040,235466,63,30852],[1236463,1824040,235466,63,30852],[1236463,1824040,235466,63,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node367,node368,node369,node370,node371,node372,node373,node374,node375,node376,node377,node378]
set_option maxHeartbeats 4000000 in
theorem node380 : search G positives 5 [1236463,235466,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node381 : search G positives 5 [2057776,235466,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node382 : search G positives 5 [2057776,235466,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node383 : search G positives 5 [375775,235466,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node384 : search G positives 6 [235466,63,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [235466,63,30852,233736,860688,1721376] = [[235466,63,30852,233736,860688,1721376],[1861685,63,30852,233736,860688,1721376],[1861685,63,30852,233736,860688,1721376],[1861685,63,30852,233736,860688,1721376],[66048,235466,63,30852,233736,1721376],[1824746,63,30852,233736,860688,1721376],[1824746,235466,63,30852,233736,860688],[2097088,235466,30852,233736,860688,1721376],[2097088,235466,30852,233736,860688,1721376],[2097088,235466,30852,233736,860688,1721376],[233791,235466,63,30852,860688,1721376],[860735,235466,30852,233736,860688,1721376],[860735,235466,63,30852,233736,1721376],[32,235466,63,30852,233736,860688],[262094,63,30852,233736,860688,1721376],[2066299,235466,63,233736,860688,1721376],[2066299,235466,63,233736,860688,1721376],[2066299,235466,63,233736,860688,1721376],[883348,235466,63,233736,860688,1721376],[883348,235466,63,30852,233736,1721376],[1735844,235466,63,233736,860688,1721376],[1735844,235466,63,30852,233736,860688],[1863415,235466,63,30852,860688,1721376],[1863415,235466,63,30852,860688,1721376],[1863415,235466,63,30852,860688,1721376],[1028888,235466,63,30852,233736,1721376],[1824040,235466,63,30852,860688,1721376],[1824040,235466,63,30852,233736,860688],[1824040,235466,63,30852,860688],[1236463,235466,63,30852,233736,1721376],[1236463,235466,63,30852,233736,1721376],[1236463,235466,63,30852,233736,1721376],[2057776,235466,63,30852,233736,1721376],[2057776,235466,63,30852,233736,860688],[375775,235466,63,30852,233736,860688],[375775,235466,63,30852,233736,860688],[375775,235466,63,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node8,node349,node350,node351,node352,node353,node354,node355,node356,node357,node267,node358,node359,node360,node361,node362,node363,node364,node365,node366,node379,node380,node381,node382,node383]
set_option maxHeartbeats 4000000 in
theorem node385 : search G positives 5 [1861685,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node386 : search G positives 5 [66048,235466,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node387 : search G positives 5 [1030106,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node388 : search G positives 5 [1824746,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node389 : search G positives 5 [1824746,235466,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node390 : search G positives 5 [2097088,235466,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node391 : search G positives 5 [2047,235466,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node392 : search G positives 5 [860735,235466,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node393 : search G positives 5 [860735,235466,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node394 : search G positives 5 [32,235466,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node395 : search G positives 5 [2095165,235466,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node396 : search G positives 5 [32710,235466,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node397 : search G positives 5 [512,235466,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node398 : search G positives 5 [1722338,235466,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node399 : search G positives 5 [1722338,235466,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node400 : search G positives 4 [1722338,235466,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node401 : search G positives 4 [374813,235466,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node402 : search G positives 4 [1861685,1722338,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node403 : search G positives 4 [66048,1722338,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node404 : search G positives 4 [2097088,1722338,235466,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node405 : search G positives 4 [860735,1722338,235466,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node406 : search G positives 4 [860735,1722338,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node407 : search G positives 4 [1736678,1722338,235466,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node408 : search G positives 4 [2066299,1722338,235466,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node409 : search G positives 4 [883348,1722338,235466,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node410 : search G positives 4 [883348,1722338,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node411 : search G positives 4 [524800,1722338,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node412 : search G positives 4 [1236463,1722338,235466,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node413 : search G positives 5 [1722338,235466,63,30852,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [1722338,235466,63,30852,860688] = [[1722338,235466,63,30852,860688],[374813,235466,63,30852,860688],[374813,235466,63,30852,860688],[374813,235466,63,30852,860688],[1861685,1722338,63,30852,860688],[1861685,1722338,63,30852,860688],[1861685,1722338,63,30852,860688],[66048,1722338,235466,63,30852],[2097088,1722338,235466,30852,860688],[2097088,1722338,235466,30852,860688],[2097088,1722338,235466,30852,860688],[860735,1722338,235466,30852,860688],[860735,1722338,235466,63,30852],[1736678,1722338,235466,63,860688],[2066299,1722338,235466,63,860688],[2066299,1722338,235466,63,860688],[2066299,1722338,235466,63,860688],[883348,1722338,235466,63,860688],[883348,1722338,235466,63,30852],[524800,1722338,235466,63,30852],[1236463,1722338,235466,63,30852],[1236463,1722338,235466,63,30852],[1236463,1722338,235466,63,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node400,node401,node402,node403,node404,node405,node406,node407,node408,node409,node410,node411,node412]
set_option maxHeartbeats 4000000 in
theorem node414 : search G positives 5 [2066299,235466,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node415 : search G positives 5 [883348,235466,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node416 : search G positives 5 [883348,235466,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node417 : search G positives 5 [1735844,235466,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node418 : search G positives 5 [1735844,235466,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node419 : search G positives 5 [1236463,235466,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node420 : search G positives 5 [2057776,235466,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node421 : search G positives 5 [2057776,235466,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node422 : search G positives 5 [375775,235466,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node423 : search G positives 6 [235466,63,1986,30852,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [235466,63,1986,30852,860688,1721376] = [[235466,63,1986,30852,860688,1721376],[1861685,63,1986,30852,860688,1721376],[1861685,63,1986,30852,860688,1721376],[1861685,63,1986,30852,860688,1721376],[66048,235466,63,1986,30852,1721376],[1030106,63,1986,30852,860688,1721376],[1824746,63,1986,30852,860688,1721376],[1824746,235466,63,1986,30852,860688],[2097088,235466,1986,30852,860688,1721376],[2097088,235466,1986,30852,860688,1721376],[2097088,235466,1986,30852,860688,1721376],[2047,235466,63,30852,860688,1721376],[860735,235466,1986,30852,860688,1721376],[860735,235466,63,1986,30852,1721376],[32,235466,63,1986,30852,860688],[2095165,235466,63,30852,860688,1721376],[2095165,235466,63,30852,860688,1721376],[2095165,235466,63,30852,860688,1721376],[32710,235466,63,1986,860688,1721376],[512,235466,63,1986,30852,1721376],[1722338,235466,63,30852,860688,1721376],[1722338,235466,63,1986,30852,860688],[1722338,235466,63,30852,860688],[2066299,235466,63,1986,860688,1721376],[2066299,235466,63,1986,860688,1721376],[2066299,235466,63,1986,860688,1721376],[883348,235466,63,1986,860688,1721376],[883348,235466,63,1986,30852,1721376],[1735844,235466,63,1986,860688,1721376],[1735844,235466,63,1986,30852,860688],[1236463,235466,63,1986,30852,1721376],[1236463,235466,63,1986,30852,1721376],[1236463,235466,63,1986,30852,1721376],[2057776,235466,63,1986,30852,1721376],[2057776,235466,63,1986,30852,860688],[375775,235466,63,1986,30852,860688],[375775,235466,63,1986,30852,860688],[375775,235466,63,1986,30852,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node9,node385,node386,node387,node388,node389,node390,node391,node392,node393,node394,node395,node396,node397,node398,node399,node413,node414,node415,node416,node417,node418,node419,node420,node421,node422]
set_option maxHeartbeats 4000000 in
theorem node424 : search G positives 6 [512,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node425 : search G positives 5 [2096639,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node426 : search G positives 5 [31364,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node427 : search G positives 5 [31364,512,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node428 : search G positives 5 [234248,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node429 : search G positives 5 [234248,512,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node430 : search G positives 5 [1721888,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node431 : search G positives 5 [1721888,512,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node432 : search G positives 5 [575,512,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node433 : search G positives 5 [575,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node434 : search G positives 4 [575,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node435 : search G positives 4 [2096576,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node436 : search G positives 4 [514,575,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node437 : search G positives 4 [32,575,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node438 : search G positives 4 [2095165,575,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node439 : search G positives 4 [32710,575,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node440 : search G positives 4 [32710,575,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node441 : search G positives 4 [235466,575,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node442 : search G positives 4 [235466,575,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node443 : search G positives 4 [1722338,575,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node444 : search G positives 4 [1722338,575,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node445 : search G positives 3 [1722338,575,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node446 : search G positives 3 [374813,575,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node447 : search G positives 3 [546,575,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node448 : search G positives 3 [2096576,1722338,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node449 : search G positives 3 [1736678,1722338,575,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node450 : search G positives 3 [1736678,575,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node451 : search G positives 3 [2066299,1722338,575,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node452 : search G positives 3 [1824746,1722338,575,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node453 : search G positives 3 [1824746,575,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node454 : search G positives 3 [1863415,1722338,575,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node455 : search G positives 4 [1722338,575,30852,233736]=false := by
  apply branches
  have cut : frontier G positives 2 [1722338,575,30852,233736] = [[1722338,575,30852,233736],[374813,575,30852,233736],[374813,575,30852,233736],[374813,575,30852,233736],[546,575,30852,233736],[2096576,1722338,30852,233736],[2096576,1722338,30852,233736],[2096576,1722338,30852,233736],[1736678,1722338,575,233736],[1736678,575,30852,233736],[2066299,1722338,575,233736],[2066299,1722338,575,233736],[2066299,1722338,575,233736],[1824746,1722338,575,30852],[1824746,575,30852,233736],[1863415,1722338,575,30852],[1863415,1722338,575,30852],[1863415,1722338,575,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node445,node446,node447,node448,node449,node450,node451,node452,node453,node454]
set_option maxHeartbeats 4000000 in
theorem node456 : search G positives 4 [2066299,575,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node457 : search G positives 4 [1735844,575,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node458 : search G positives 4 [1735844,575,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node459 : search G positives 4 [1863415,575,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node460 : search G positives 4 [1824040,575,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node461 : search G positives 4 [1824040,575,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node462 : search G positives 4 [375775,575,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node463 : search G positives 5 [575,1986,30852,233736,1721376]=false := by
  apply branches
  have cut : frontier G positives 3 [575,1986,30852,233736,1721376] = [[575,1986,30852,233736,1721376],[2096576,1986,30852,233736,1721376],[2096576,1986,30852,233736,1721376],[2096576,1986,30852,233736,1721376],[514,575,30852,233736,1721376],[32,575,1986,30852,233736],[2095165,575,30852,233736,1721376],[2095165,575,30852,233736,1721376],[2095165,575,30852,233736,1721376],[32710,575,30852,233736,1721376],[32710,575,1986,233736,1721376],[235466,575,30852,233736,1721376],[235466,575,1986,30852,1721376],[1722338,575,30852,233736,1721376],[1722338,575,1986,30852,233736],[1722338,575,30852,233736],[2066299,575,1986,233736,1721376],[2066299,575,1986,233736,1721376],[2066299,575,1986,233736,1721376],[1735844,575,1986,233736,1721376],[1735844,575,1986,30852,233736],[1863415,575,1986,30852,1721376],[1863415,575,1986,30852,1721376],[1863415,575,1986,30852,1721376],[1824040,575,1986,30852,1721376],[1824040,575,1986,30852,233736],[375775,575,1986,30852,233736],[375775,575,1986,30852,233736],[375775,575,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node434,node435,node436,node437,node438,node439,node440,node441,node442,node443,node444,node455,node456,node457,node458,node459,node460,node461,node462]
set_option maxHeartbeats 4000000 in
theorem node464 : search G positives 5 [2097088,512,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node465 : search G positives 5 [2,512,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node466 : search G positives 5 [32,512,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node467 : search G positives 5 [2095165,512,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node468 : search G positives 5 [32710,512,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node469 : search G positives 5 [32710,512,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node470 : search G positives 5 [235466,512,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node471 : search G positives 5 [235466,512,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node472 : search G positives 5 [1722338,512,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node473 : search G positives 5 [1722338,512,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node474 : search G positives 4 [1722338,512,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node475 : search G positives 4 [374813,512,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node476 : search G positives 4 [2096639,1722338,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node477 : search G positives 4 [31364,1722338,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node478 : search G positives 4 [31364,1722338,512,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node479 : search G positives 4 [234248,1722338,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node480 : search G positives 4 [234248,1722338,512,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node481 : search G positives 4 [34,512,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node482 : search G positives 4 [575,1722338,512,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node483 : search G positives 4 [575,1722338,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node484 : search G positives 3 [575,1722338,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node485 : search G positives 3 [1736678,575,1722338,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node486 : search G positives 3 [2066299,575,1722338,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node487 : search G positives 3 [1824746,575,1722338,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node488 : search G positives 3 [1863415,575,1722338,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node489 : search G positives 4 [575,1722338,30852,233736]=false := by
  apply branches
  have cut : frontier G positives 2 [575,1722338,30852,233736] = [[575,1722338,30852,233736],[2096576,1722338,30852,233736],[2096576,1722338,30852,233736],[2096576,1722338,30852,233736],[546,575,30852,233736],[374813,575,30852,233736],[374813,575,30852,233736],[374813,575,30852,233736],[1736678,575,1722338,233736],[1736678,575,30852,233736],[2066299,575,1722338,233736],[2066299,575,1722338,233736],[2066299,575,1722338,233736],[1824746,575,1722338,30852],[1824746,575,30852,233736],[1863415,575,1722338,30852],[1863415,575,1722338,30852],[1863415,575,1722338,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node484,node448,node447,node446,node485,node450,node486,node487,node453,node488]
set_option maxHeartbeats 4000000 in
theorem node490 : search G positives 4 [2097088,1722338,512,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node491 : search G positives 4 [1736678,1722338,512,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node492 : search G positives 4 [1736678,512,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node493 : search G positives 4 [2066299,1722338,512,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node494 : search G positives 4 [1824746,1722338,512,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node495 : search G positives 4 [1824746,512,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node496 : search G positives 4 [1863415,1722338,512,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node497 : search G positives 5 [1722338,512,63,30852,233736]=false := by
  apply branches
  have cut : frontier G positives 3 [1722338,512,63,30852,233736] = [[1722338,512,63,30852,233736],[374813,512,63,30852,233736],[374813,512,63,30852,233736],[374813,512,63,30852,233736],[2096639,1722338,63,30852,233736],[2096639,1722338,63,30852,233736],[2096639,1722338,63,30852,233736],[31364,1722338,63,30852,233736],[31364,1722338,512,63,233736],[234248,1722338,63,30852,233736],[234248,1722338,512,63,30852],[34,512,63,30852,233736],[575,1722338,512,30852,233736],[575,1722338,63,30852,233736],[575,1722338,30852,233736],[2097088,1722338,512,30852,233736],[2097088,1722338,512,30852,233736],[2097088,1722338,512,30852,233736],[1736678,1722338,512,63,233736],[1736678,512,63,30852,233736],[2066299,1722338,512,63,233736],[2066299,1722338,512,63,233736],[2066299,1722338,512,63,233736],[1824746,1722338,512,63,30852],[1824746,512,63,30852,233736],[1863415,1722338,512,63,30852],[1863415,1722338,512,63,30852],[1863415,1722338,512,63,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node474,node475,node476,node477,node478,node479,node480,node481,node482,node483,node489,node490,node491,node492,node493,node494,node495,node496]
set_option maxHeartbeats 4000000 in
theorem node498 : search G positives 5 [2066299,512,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node499 : search G positives 5 [1735844,512,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node500 : search G positives 5 [1735844,512,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node501 : search G positives 5 [1863415,512,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node502 : search G positives 5 [1824040,512,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node503 : search G positives 5 [1824040,512,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node504 : search G positives 5 [375775,512,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node505 : search G positives 6 [512,63,1986,30852,233736,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [512,63,1986,30852,233736,1721376] = [[512,63,1986,30852,233736,1721376],[2096639,63,1986,30852,233736,1721376],[2096639,63,1986,30852,233736,1721376],[2096639,63,1986,30852,233736,1721376],[31364,63,1986,30852,233736,1721376],[31364,512,63,1986,233736,1721376],[234248,63,1986,30852,233736,1721376],[234248,512,63,1986,30852,1721376],[1721888,63,1986,30852,233736,1721376],[1721888,512,63,1986,30852,233736],[575,512,1986,30852,233736,1721376],[575,63,1986,30852,233736,1721376],[575,1986,30852,233736,1721376],[2097088,512,1986,30852,233736,1721376],[2097088,512,1986,30852,233736,1721376],[2097088,512,1986,30852,233736,1721376],[2,512,63,30852,233736,1721376],[32,512,63,1986,30852,233736],[2095165,512,63,30852,233736,1721376],[2095165,512,63,30852,233736,1721376],[2095165,512,63,30852,233736,1721376],[32710,512,63,30852,233736,1721376],[32710,512,63,1986,233736,1721376],[235466,512,63,30852,233736,1721376],[235466,512,63,1986,30852,1721376],[1722338,512,63,30852,233736,1721376],[1722338,512,63,1986,30852,233736],[1722338,512,63,30852,233736],[2066299,512,63,1986,233736,1721376],[2066299,512,63,1986,233736,1721376],[2066299,512,63,1986,233736,1721376],[1735844,512,63,1986,233736,1721376],[1735844,512,63,1986,30852,233736],[1863415,512,63,1986,30852,1721376],[1863415,512,63,1986,30852,1721376],[1863415,512,63,1986,30852,1721376],[1824040,512,63,1986,30852,1721376],[1824040,512,63,1986,30852,233736],[375775,512,63,1986,30852,233736],[375775,512,63,1986,30852,233736],[375775,512,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node10,node425,node426,node427,node428,node429,node430,node431,node432,node433,node463,node464,node465,node466,node467,node468,node469,node470,node471,node472,node473,node497,node498,node499,node500,node501,node502,node503,node504]
set_option maxHeartbeats 4000000 in
theorem node506 : search G positives 6 [862162,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node507 : search G positives 6 [1024,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node508 : search G positives 5 [32710,1722338,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node509 : search G positives 5 [235466,1722338,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node510 : search G positives 5 [512,1722338,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node511 : search G positives 5 [1735844,1722338,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node512 : search G positives 5 [1824040,1722338,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node513 : search G positives 5 [524800,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node514 : search G positives 6 [1722338,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [1722338,63,1986,30852,233736,860688,1721376] = [[32710,1722338,63,233736,860688,1721376],[235466,1722338,63,30852,860688,1721376],[512,1722338,63,30852,233736,1721376],[1736678,63,1986,233736,860688,1721376],[1735844,1722338,63,1986,233736,860688],[1824746,63,1986,30852,860688,1721376],[1824040,1722338,63,1986,30852,860688],[524800,63,1986,30852,233736,1721376]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node508,node509,node510,node306,node511,node388,node512,node513]
set_option maxHeartbeats 4000000 in
theorem node515 : search G positives 5 [374813,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node516 : search G positives 5 [2097088,1722338,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node517 : search G positives 5 [860735,1722338,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node518 : search G positives 5 [860735,1722338,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node519 : search G positives 5 [1721407,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node520 : search G positives 5 [1736678,1722338,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node521 : search G positives 5 [2066299,1722338,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node522 : search G positives 5 [883348,1722338,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node523 : search G positives 5 [883348,1722338,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node524 : search G positives 5 [1735844,1722338,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node525 : search G positives 5 [1735844,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node526 : search G positives 4 [1735844,1722338,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node527 : search G positives 4 [361307,1722338,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node528 : search G positives 4 [374813,1735844,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node529 : search G positives 4 [2097088,1735844,1722338,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node530 : search G positives 4 [860735,1735844,1722338,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node531 : search G positives 4 [860735,1735844,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node532 : search G positives 4 [1824746,1735844,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node533 : search G positives 4 [1863415,1735844,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node534 : search G positives 4 [1028888,1735844,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node535 : search G positives 4 [1028888,1735844,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node536 : search G positives 4 [2064052,1735844,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node537 : search G positives 4 [524800,1735844,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node538 : search G positives 4 [1236463,1735844,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node539 : search G positives 5 [1735844,1722338,63,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [1735844,1722338,63,233736,860688] = [[1735844,1722338,63,233736,860688],[361307,1722338,63,233736,860688],[361307,1722338,63,233736,860688],[361307,1722338,63,233736,860688],[374813,1735844,63,233736,860688],[374813,1735844,63,233736,860688],[374813,1735844,63,233736,860688],[2097088,1735844,1722338,233736,860688],[2097088,1735844,1722338,233736,860688],[2097088,1735844,1722338,233736,860688],[860735,1735844,1722338,233736,860688],[860735,1735844,1722338,63,233736],[1824746,1735844,1722338,63,860688],[1863415,1735844,1722338,63,860688],[1863415,1735844,1722338,63,860688],[1863415,1735844,1722338,63,860688],[1028888,1735844,1722338,63,860688],[1028888,1735844,1722338,63,233736],[2064052,1735844,1722338,63,233736],[524800,1735844,1722338,63,233736],[1236463,1735844,1722338,63,233736],[1236463,1735844,1722338,63,233736],[1236463,1735844,1722338,63,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node526,node527,node528,node529,node530,node531,node532,node533,node534,node535,node536,node537,node538]
set_option maxHeartbeats 4000000 in
theorem node540 : search G positives 5 [1824746,1722338,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node541 : search G positives 5 [1863415,1722338,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node542 : search G positives 5 [1028888,1722338,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node543 : search G positives 5 [1028888,1722338,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node544 : search G positives 5 [1824040,1722338,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node545 : search G positives 5 [1824040,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node546 : search G positives 4 [1824040,1722338,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node547 : search G positives 4 [273111,1722338,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node548 : search G positives 4 [374813,1824040,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node549 : search G positives 4 [2097088,1824040,1722338,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node550 : search G positives 4 [860735,1824040,1722338,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node551 : search G positives 4 [860735,1824040,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node552 : search G positives 4 [1736678,1824040,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node553 : search G positives 4 [2066299,1824040,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node554 : search G positives 4 [883348,1824040,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node555 : search G positives 4 [883348,1824040,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node556 : search G positives 4 [2094904,1824040,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node557 : search G positives 4 [524800,1824040,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node558 : search G positives 4 [1236463,1824040,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node559 : search G positives 5 [1824040,1722338,63,30852,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [1824040,1722338,63,30852,860688] = [[1824040,1722338,63,30852,860688],[273111,1722338,63,30852,860688],[273111,1722338,63,30852,860688],[273111,1722338,63,30852,860688],[374813,1824040,63,30852,860688],[374813,1824040,63,30852,860688],[374813,1824040,63,30852,860688],[2097088,1824040,1722338,30852,860688],[2097088,1824040,1722338,30852,860688],[2097088,1824040,1722338,30852,860688],[860735,1824040,1722338,30852,860688],[860735,1824040,1722338,63,30852],[1736678,1824040,1722338,63,860688],[2066299,1824040,1722338,63,860688],[2066299,1824040,1722338,63,860688],[2066299,1824040,1722338,63,860688],[883348,1824040,1722338,63,860688],[883348,1824040,1722338,63,30852],[2094904,1824040,1722338,63,30852],[524800,1824040,1722338,63,30852],[1236463,1824040,1722338,63,30852],[1236463,1824040,1722338,63,30852],[1236463,1824040,1722338,63,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node546,node547,node548,node549,node550,node551,node552,node553,node554,node555,node556,node557,node558]
set_option maxHeartbeats 4000000 in
theorem node560 : search G positives 5 [524800,1722338,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node561 : search G positives 5 [1236463,1722338,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node562 : search G positives 5 [524288,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node563 : search G positives 5 [2057776,1722338,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node564 : search G positives 5 [375775,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node565 : search G positives 6 [1722338,63,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [1722338,63,30852,233736,860688,1721376] = [[1722338,63,30852,233736,860688,1721376],[374813,63,30852,233736,860688,1721376],[374813,63,30852,233736,860688,1721376],[374813,63,30852,233736,860688,1721376],[2097088,1722338,30852,233736,860688,1721376],[2097088,1722338,30852,233736,860688,1721376],[2097088,1722338,30852,233736,860688,1721376],[860735,1722338,30852,233736,860688,1721376],[860735,1722338,63,30852,233736,1721376],[1721407,1722338,63,30852,233736,860688],[1736678,1722338,63,233736,860688,1721376],[1736678,63,30852,233736,860688,1721376],[2066299,1722338,63,233736,860688,1721376],[2066299,1722338,63,233736,860688,1721376],[2066299,1722338,63,233736,860688,1721376],[883348,1722338,63,233736,860688,1721376],[883348,1722338,63,30852,233736,1721376],[1735844,1722338,63,233736,860688,1721376],[1735844,1722338,63,30852,233736,860688],[1735844,1722338,63,233736,860688],[1824746,1722338,63,30852,860688,1721376],[1824746,63,30852,233736,860688,1721376],[1863415,1722338,63,30852,860688,1721376],[1863415,1722338,63,30852,860688,1721376],[1863415,1722338,63,30852,860688,1721376],[1028888,1722338,63,30852,860688,1721376],[1028888,1722338,63,30852,233736,1721376],[1824040,1722338,63,30852,860688,1721376],[1824040,1722338,63,30852,233736,860688],[1824040,1722338,63,30852,860688],[524800,1722338,63,30852,233736,1721376],[1236463,1722338,63,30852,233736,1721376],[1236463,1722338,63,30852,233736,1721376],[1236463,1722338,63,30852,233736,1721376],[524288,1722338,63,30852,233736,860688],[2057776,1722338,63,30852,233736,1721376],[375775,1722338,63,30852,233736,860688],[375775,1722338,63,30852,233736,860688],[375775,1722338,63,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node11,node515,node516,node517,node518,node519,node520,node269,node521,node522,node523,node524,node525,node539,node540,node351,node541,node542,node543,node544,node545,node559,node560,node561,node562,node563,node564]
set_option maxHeartbeats 4000000 in
theorem node566 : search G positives 5 [374813,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node567 : search G positives 5 [34,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node568 : search G positives 5 [2097088,1722338,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node569 : search G positives 5 [2047,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node570 : search G positives 5 [860735,1722338,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node571 : search G positives 5 [860735,1722338,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node572 : search G positives 5 [2095165,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node573 : search G positives 5 [32710,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node574 : search G positives 5 [32710,1722338,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node575 : search G positives 4 [32710,1722338,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node576 : search G positives 4 [8704,32710,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node577 : search G positives 4 [2097088,32710,1722338,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node578 : search G positives 4 [860735,32710,1722338,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node579 : search G positives 4 [860735,32710,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node580 : search G positives 4 [1824746,32710,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node581 : search G positives 4 [1863415,32710,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node582 : search G positives 4 [1028888,32710,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node583 : search G positives 4 [1028888,32710,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node584 : search G positives 4 [524800,32710,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node585 : search G positives 4 [1236463,32710,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node586 : search G positives 5 [32710,1722338,63,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [32710,1722338,63,233736,860688] = [[32710,1722338,63,233736,860688],[2064441,1722338,63,233736,860688],[2064441,1722338,63,233736,860688],[2064441,1722338,63,233736,860688],[8704,32710,1722338,63,233736],[374813,32710,63,233736,860688],[374813,32710,63,233736,860688],[374813,32710,63,233736,860688],[2097088,32710,1722338,233736,860688],[2097088,32710,1722338,233736,860688],[2097088,32710,1722338,233736,860688],[860735,32710,1722338,233736,860688],[860735,32710,1722338,63,233736],[1824746,32710,1722338,63,860688],[1863415,32710,1722338,63,860688],[1863415,32710,1722338,63,860688],[1863415,32710,1722338,63,860688],[1028888,32710,1722338,63,860688],[1028888,32710,1722338,63,233736],[524800,32710,1722338,63,233736],[1236463,32710,1722338,63,233736],[1236463,32710,1722338,63,233736],[1236463,32710,1722338,63,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node575,node320,node576,node319,node577,node578,node579,node580,node581,node582,node583,node584,node585]
set_option maxHeartbeats 4000000 in
theorem node587 : search G positives 5 [235466,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node588 : search G positives 5 [235466,1722338,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node589 : search G positives 4 [235466,1722338,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node590 : search G positives 4 [66048,235466,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node591 : search G positives 4 [2097088,235466,1722338,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node592 : search G positives 4 [860735,235466,1722338,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node593 : search G positives 4 [860735,235466,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node594 : search G positives 4 [1736678,235466,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node595 : search G positives 4 [2066299,235466,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node596 : search G positives 4 [883348,235466,1722338,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node597 : search G positives 4 [883348,235466,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node598 : search G positives 4 [524800,235466,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node599 : search G positives 4 [1236463,235466,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node600 : search G positives 5 [235466,1722338,63,30852,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [235466,1722338,63,30852,860688] = [[235466,1722338,63,30852,860688],[1861685,1722338,63,30852,860688],[1861685,1722338,63,30852,860688],[1861685,1722338,63,30852,860688],[66048,235466,1722338,63,30852],[374813,235466,63,30852,860688],[374813,235466,63,30852,860688],[374813,235466,63,30852,860688],[2097088,235466,1722338,30852,860688],[2097088,235466,1722338,30852,860688],[2097088,235466,1722338,30852,860688],[860735,235466,1722338,30852,860688],[860735,235466,1722338,63,30852],[1736678,235466,1722338,63,860688],[2066299,235466,1722338,63,860688],[2066299,235466,1722338,63,860688],[2066299,235466,1722338,63,860688],[883348,235466,1722338,63,860688],[883348,235466,1722338,63,30852],[524800,235466,1722338,63,30852],[1236463,235466,1722338,63,30852],[1236463,235466,1722338,63,30852],[1236463,235466,1722338,63,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node589,node402,node590,node401,node591,node592,node593,node594,node595,node596,node597,node598,node599]
set_option maxHeartbeats 4000000 in
theorem node601 : search G positives 5 [512,1722338,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node602 : search G positives 5 [512,1722338,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node603 : search G positives 4 [512,1722338,63,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node604 : search G positives 4 [31364,512,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node605 : search G positives 4 [234248,512,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node606 : search G positives 4 [575,512,1722338,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node607 : search G positives 4 [2097088,512,1722338,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node608 : search G positives 4 [1736678,512,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node609 : search G positives 4 [2066299,512,1722338,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node610 : search G positives 4 [1824746,512,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node611 : search G positives 4 [1863415,512,1722338,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node612 : search G positives 5 [512,1722338,63,30852,233736]=false := by
  apply branches
  have cut : frontier G positives 3 [512,1722338,63,30852,233736] = [[512,1722338,63,30852,233736],[2096639,1722338,63,30852,233736],[2096639,1722338,63,30852,233736],[2096639,1722338,63,30852,233736],[31364,1722338,63,30852,233736],[31364,512,1722338,63,233736],[234248,1722338,63,30852,233736],[234248,512,1722338,63,30852],[374813,512,63,30852,233736],[374813,512,63,30852,233736],[374813,512,63,30852,233736],[575,512,1722338,30852,233736],[575,1722338,63,30852,233736],[575,1722338,30852,233736],[34,512,63,30852,233736],[2097088,512,1722338,30852,233736],[2097088,512,1722338,30852,233736],[2097088,512,1722338,30852,233736],[1736678,512,1722338,63,233736],[1736678,512,63,30852,233736],[2066299,512,1722338,63,233736],[2066299,512,1722338,63,233736],[2066299,512,1722338,63,233736],[1824746,512,1722338,63,30852],[1824746,512,63,30852,233736],[1863415,512,1722338,63,30852],[1863415,512,1722338,63,30852],[1863415,512,1722338,63,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node603,node476,node477,node604,node479,node605,node475,node606,node483,node489,node481,node607,node608,node492,node609,node610,node495,node611]
set_option maxHeartbeats 4000000 in
theorem node613 : search G positives 5 [1736678,1722338,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node614 : search G positives 5 [2066299,1722338,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node615 : search G positives 5 [883348,1722338,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node616 : search G positives 5 [883348,1722338,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node617 : search G positives 5 [1824746,1722338,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node618 : search G positives 5 [1863415,1722338,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node619 : search G positives 5 [1028888,1722338,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node620 : search G positives 5 [1028888,1722338,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node621 : search G positives 5 [524800,1722338,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node622 : search G positives 5 [2058226,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node623 : search G positives 5 [1236463,1722338,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node624 : search G positives 6 [1722338,63,1986,30852,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 4 [1722338,63,1986,30852,233736,860688] = [[1722338,63,1986,30852,233736,860688],[374813,63,1986,30852,233736,860688],[374813,63,1986,30852,233736,860688],[374813,63,1986,30852,233736,860688],[34,63,1986,30852,233736,860688],[2097088,1722338,1986,30852,233736,860688],[2097088,1722338,1986,30852,233736,860688],[2097088,1722338,1986,30852,233736,860688],[2047,1722338,63,30852,233736,860688],[860735,1722338,1986,30852,233736,860688],[860735,1722338,63,1986,30852,233736],[2095165,1722338,63,30852,233736,860688],[2095165,1722338,63,30852,233736,860688],[2095165,1722338,63,30852,233736,860688],[32710,1722338,63,30852,233736,860688],[32710,1722338,63,1986,233736,860688],[32710,1722338,63,233736,860688],[235466,1722338,63,30852,233736,860688],[235466,1722338,63,1986,30852,860688],[235466,1722338,63,30852,860688],[512,1722338,63,30852,233736,860688],[512,1722338,63,1986,30852,233736],[512,1722338,63,30852,233736],[1736678,1722338,63,1986,233736,860688],[1736678,63,1986,30852,233736,860688],[2066299,1722338,63,1986,233736,860688],[2066299,1722338,63,1986,233736,860688],[2066299,1722338,63,1986,233736,860688],[883348,1722338,63,1986,233736,860688],[883348,1722338,63,1986,30852,233736],[1824746,1722338,63,1986,30852,860688],[1824746,63,1986,30852,233736,860688],[1863415,1722338,63,1986,30852,860688],[1863415,1722338,63,1986,30852,860688],[1863415,1722338,63,1986,30852,860688],[1028888,1722338,63,1986,30852,860688],[1028888,1722338,63,1986,30852,233736],[524800,1722338,63,1986,30852,233736],[2058226,63,1986,30852,233736,860688],[1236463,1722338,63,1986,30852,233736],[1236463,1722338,63,1986,30852,233736],[1236463,1722338,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node12,node566,node567,node568,node569,node570,node571,node572,node573,node574,node586,node587,node588,node600,node601,node602,node612,node613,node261,node614,node615,node616,node617,node344,node618,node619,node620,node621,node622,node623]
set_option maxHeartbeats 4000000 in
theorem node625 : search G positives 6 [2066299,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node626 : search G positives 5 [30852,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node627 : search G positives 5 [2097088,2066299,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node628 : search G positives 5 [860735,2066299,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node629 : search G positives 5 [860735,2066299,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node630 : search G positives 5 [32,2066299,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node631 : search G positives 5 [1858,2066299,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node632 : search G positives 5 [2066427,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node633 : search G positives 5 [2095165,2066299,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node634 : search G positives 5 [235466,2066299,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node635 : search G positives 5 [235466,2066299,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node636 : search G positives 5 [512,2066299,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node637 : search G positives 5 [1722338,2066299,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node638 : search G positives 5 [1722338,2066299,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node639 : search G positives 5 [1863415,2066299,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node640 : search G positives 5 [1028888,2066299,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node641 : search G positives 5 [1028888,2066299,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node642 : search G positives 5 [1824040,2066299,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node643 : search G positives 5 [1824040,2066299,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node644 : search G positives 5 [852496,2066299,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node645 : search G positives 5 [2074491,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node646 : search G positives 5 [1236463,2066299,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node647 : search G positives 5 [2057776,2066299,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node648 : search G positives 5 [2057776,2066299,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node649 : search G positives 5 [1704992,2066299,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node650 : search G positives 5 [2082683,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node651 : search G positives 5 [375775,2066299,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node652 : search G positives 6 [2066299,63,1986,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [2066299,63,1986,233736,860688,1721376] = [[2066299,63,1986,233736,860688,1721376],[30852,63,1986,233736,860688,1721376],[30852,63,1986,233736,860688,1721376],[30852,63,1986,233736,860688,1721376],[2097088,2066299,1986,233736,860688,1721376],[2097088,2066299,1986,233736,860688,1721376],[2097088,2066299,1986,233736,860688,1721376],[860735,2066299,1986,233736,860688,1721376],[860735,2066299,63,1986,233736,1721376],[32,2066299,63,1986,233736,860688],[1858,2066299,63,233736,860688,1721376],[2066427,63,1986,233736,860688,1721376],[2095165,2066299,63,233736,860688,1721376],[2095165,2066299,63,233736,860688,1721376],[2095165,2066299,63,233736,860688,1721376],[235466,2066299,63,233736,860688,1721376],[235466,2066299,63,1986,860688,1721376],[512,2066299,63,1986,233736,1721376],[1722338,2066299,63,233736,860688,1721376],[1722338,2066299,63,1986,233736,860688],[1863415,2066299,63,1986,860688,1721376],[1863415,2066299,63,1986,860688,1721376],[1863415,2066299,63,1986,860688,1721376],[1028888,2066299,63,1986,860688,1721376],[1028888,2066299,63,1986,233736,1721376],[1824040,2066299,63,1986,860688,1721376],[1824040,2066299,63,1986,233736,860688],[852496,2066299,63,1986,233736,1721376],[2074491,63,1986,233736,860688,1721376],[1236463,2066299,63,1986,233736,1721376],[1236463,2066299,63,1986,233736,1721376],[1236463,2066299,63,1986,233736,1721376],[2057776,2066299,63,1986,233736,1721376],[2057776,2066299,63,1986,233736,860688],[1704992,2066299,63,1986,233736,860688],[2082683,63,1986,233736,860688,1721376],[375775,2066299,63,1986,233736,860688],[375775,2066299,63,1986,233736,860688],[375775,2066299,63,1986,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node13,node626,node627,node628,node629,node630,node631,node632,node633,node634,node635,node636,node637,node638,node639,node640,node641,node642,node643,node644,node645,node646,node647,node648,node649,node650,node651]
set_option maxHeartbeats 4000000 in
theorem node653 : search G positives 5 [864784,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node654 : search G positives 5 [1725472,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node655 : search G positives 5 [4159,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node656 : search G positives 5 [6082,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node657 : search G positives 5 [260492,4096,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node658 : search G positives 5 [1735844,4096,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node659 : search G positives 5 [1824040,4096,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node660 : search G positives 6 [4096,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [4096,63,1986,30852,233736,860688,1721376] = [[864784,63,1986,30852,233736,1721376],[1725472,63,1986,30852,233736,860688],[4159,1986,30852,233736,860688,1721376],[6082,63,30852,233736,860688,1721376],[260492,4096,63,1986,860688,1721376],[1735844,4096,63,1986,233736,860688],[1824040,4096,63,1986,30852,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node653,node654,node655,node656,node657,node658,node659]
set_option maxHeartbeats 4000000 in
theorem node661 : search G positives 6 [260492,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node662 : search G positives 6 [8192,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node663 : search G positives 6 [883348,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node664 : search G positives 5 [1213803,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node665 : search G positives 5 [2064052,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node666 : search G positives 5 [2064052,883348,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node667 : search G positives 5 [2097088,883348,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node668 : search G positives 5 [860735,883348,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node669 : search G positives 5 [32,883348,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node670 : search G positives 5 [2095165,883348,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node671 : search G positives 5 [235466,883348,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node672 : search G positives 5 [235466,883348,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node673 : search G positives 5 [1722338,883348,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node674 : search G positives 5 [1722338,883348,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node675 : search G positives 5 [1863415,883348,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node676 : search G positives 5 [1028888,883348,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node677 : search G positives 5 [1824040,883348,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node678 : search G positives 5 [1824040,883348,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node679 : search G positives 5 [1236463,883348,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node680 : search G positives 5 [2057776,883348,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node681 : search G positives 5 [2057776,883348,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node682 : search G positives 4 [2057776,883348,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node683 : search G positives 4 [39375,883348,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node684 : search G positives 4 [1213803,2057776,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node685 : search G positives 4 [2097088,2057776,883348,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node686 : search G positives 4 [2095165,2057776,883348,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node687 : search G positives 4 [235466,2057776,883348,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node688 : search G positives 4 [235466,2057776,883348,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node689 : search G positives 4 [2094904,2057776,883348,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node690 : search G positives 4 [1863415,2057776,883348,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node691 : search G positives 5 [2057776,883348,63,1986,233736]=false := by
  apply branches
  have cut : frontier G positives 3 [2057776,883348,63,1986,233736] = [[2057776,883348,63,1986,233736],[39375,883348,63,1986,233736],[39375,883348,63,1986,233736],[39375,883348,63,1986,233736],[1213803,2057776,63,1986,233736],[1213803,2057776,63,1986,233736],[1213803,2057776,63,1986,233736],[2097088,2057776,883348,1986,233736],[2097088,2057776,883348,1986,233736],[2097088,2057776,883348,1986,233736],[2095165,2057776,883348,63,233736],[2095165,2057776,883348,63,233736],[2095165,2057776,883348,63,233736],[235466,2057776,883348,63,233736],[235466,2057776,883348,63,1986],[2094904,2057776,883348,63,1986],[1863415,2057776,883348,63,1986],[1863415,2057776,883348,63,1986],[1863415,2057776,883348,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node682,node683,node684,node685,node686,node687,node688,node689,node690]
set_option maxHeartbeats 4000000 in
theorem node692 : search G positives 5 [375775,883348,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node693 : search G positives 6 [883348,63,1986,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [883348,63,1986,233736,860688,1721376] = [[883348,63,1986,233736,860688,1721376],[1213803,63,1986,233736,860688,1721376],[1213803,63,1986,233736,860688,1721376],[1213803,63,1986,233736,860688,1721376],[2064052,63,1986,233736,860688,1721376],[2064052,883348,63,1986,233736,860688],[2097088,883348,1986,233736,860688,1721376],[2097088,883348,1986,233736,860688,1721376],[2097088,883348,1986,233736,860688,1721376],[860735,883348,1986,233736,860688,1721376],[32,883348,63,1986,233736,860688],[884694,63,1986,233736,860688,1721376],[2095165,883348,63,233736,860688,1721376],[2095165,883348,63,233736,860688,1721376],[2095165,883348,63,233736,860688,1721376],[235466,883348,63,233736,860688,1721376],[235466,883348,63,1986,860688,1721376],[1722338,883348,63,233736,860688,1721376],[1722338,883348,63,1986,233736,860688],[1863415,883348,63,1986,860688,1721376],[1863415,883348,63,1986,860688,1721376],[1863415,883348,63,1986,860688,1721376],[1028888,883348,63,1986,860688,1721376],[1824040,883348,63,1986,860688,1721376],[1824040,883348,63,1986,233736,860688],[1236463,883348,63,1986,233736,1721376],[1236463,883348,63,1986,233736,1721376],[1236463,883348,63,1986,233736,1721376],[2057776,883348,63,1986,233736,1721376],[2057776,883348,63,1986,233736,860688],[2057776,883348,63,1986,233736],[375775,883348,63,1986,233736,860688],[375775,883348,63,1986,233736,860688],[375775,883348,63,1986,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node14,node664,node665,node666,node667,node668,node669,node305,node670,node671,node672,node673,node674,node675,node676,node677,node678,node679,node680,node681,node691,node692]
set_option maxHeartbeats 4000000 in
theorem node694 : search G positives 5 [1213803,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node695 : search G positives 5 [2064052,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node696 : search G positives 5 [2064052,883348,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node697 : search G positives 5 [2097088,883348,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node698 : search G positives 5 [32,883348,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node699 : search G positives 5 [640,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node700 : search G positives 5 [2095165,883348,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node701 : search G positives 5 [32710,883348,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node702 : search G positives 5 [235466,883348,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node703 : search G positives 5 [235466,883348,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node704 : search G positives 5 [1722338,883348,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node705 : search G positives 5 [1722338,883348,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node706 : search G positives 5 [2066299,883348,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node707 : search G positives 5 [1735844,883348,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node708 : search G positives 5 [1735844,883348,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node709 : search G positives 4 [1735844,883348,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node710 : search G positives 4 [361307,883348,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node711 : search G positives 4 [1213803,1735844,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node712 : search G positives 4 [883391,1735844,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node713 : search G positives 4 [2097088,1735844,883348,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node714 : search G positives 4 [1736678,1735844,883348,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node715 : search G positives 4 [2095165,1735844,883348,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node716 : search G positives 4 [235466,1735844,883348,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node717 : search G positives 4 [235466,1735844,883348,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node718 : search G positives 4 [1863415,1735844,883348,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node719 : search G positives 5 [1735844,883348,63,1986,233736]=false := by
  apply branches
  have cut : frontier G positives 3 [1735844,883348,63,1986,233736] = [[1735844,883348,63,1986,233736],[361307,883348,63,1986,233736],[361307,883348,63,1986,233736],[361307,883348,63,1986,233736],[1213803,1735844,63,1986,233736],[1213803,1735844,63,1986,233736],[1213803,1735844,63,1986,233736],[883391,1735844,63,1986,233736],[2097088,1735844,883348,1986,233736],[2097088,1735844,883348,1986,233736],[2097088,1735844,883348,1986,233736],[1736678,1735844,883348,63,233736],[2095165,1735844,883348,63,233736],[2095165,1735844,883348,63,233736],[2095165,1735844,883348,63,233736],[235466,1735844,883348,63,233736],[235466,1735844,883348,63,1986],[1863415,1735844,883348,63,1986],[1863415,1735844,883348,63,1986],[1863415,1735844,883348,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node709,node710,node711,node712,node713,node714,node715,node716,node717,node718]
set_option maxHeartbeats 4000000 in
theorem node720 : search G positives 5 [1047452,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node721 : search G positives 5 [1863415,883348,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node722 : search G positives 5 [1824040,883348,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node723 : search G positives 5 [1824040,883348,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node724 : search G positives 5 [375775,883348,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node725 : search G positives 6 [883348,63,1986,30852,233736,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [883348,63,1986,30852,233736,1721376] = [[883348,63,1986,30852,233736,1721376],[1213803,63,1986,30852,233736,1721376],[1213803,63,1986,30852,233736,1721376],[1213803,63,1986,30852,233736,1721376],[2064052,63,1986,30852,233736,1721376],[2064052,883348,63,1986,30852,233736],[883391,63,1986,30852,233736,1721376],[2097088,883348,1986,30852,233736,1721376],[2097088,883348,1986,30852,233736,1721376],[2097088,883348,1986,30852,233736,1721376],[32,883348,63,1986,30852,233736],[640,63,1986,30852,233736,1721376],[2095165,883348,63,30852,233736,1721376],[2095165,883348,63,30852,233736,1721376],[2095165,883348,63,30852,233736,1721376],[32710,883348,63,30852,233736,1721376],[235466,883348,63,30852,233736,1721376],[235466,883348,63,1986,30852,1721376],[1722338,883348,63,30852,233736,1721376],[1722338,883348,63,1986,30852,233736],[2066299,883348,63,1986,233736,1721376],[2066299,883348,63,1986,233736,1721376],[2066299,883348,63,1986,233736,1721376],[1735844,883348,63,1986,233736,1721376],[1735844,883348,63,1986,30852,233736],[1735844,883348,63,1986,233736],[1047452,63,1986,30852,233736,1721376],[1863415,883348,63,1986,30852,1721376],[1863415,883348,63,1986,30852,1721376],[1863415,883348,63,1986,30852,1721376],[1824040,883348,63,1986,30852,1721376],[1824040,883348,63,1986,30852,233736],[375775,883348,63,1986,30852,233736],[375775,883348,63,1986,30852,233736],[375775,883348,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node15,node694,node695,node696,node70,node697,node698,node699,node700,node701,node702,node703,node704,node705,node706,node707,node708,node719,node720,node721,node722,node723,node724]
set_option maxHeartbeats 4000000 in
theorem node726 : search G positives 6 [16384,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node727 : search G positives 6 [1735844,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node728 : search G positives 5 [361307,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node729 : search G positives 5 [2097088,1735844,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node730 : search G positives 5 [860735,1735844,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node731 : search G positives 5 [860735,1735844,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node732 : search G positives 5 [1721407,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node733 : search G positives 5 [1736678,1735844,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node734 : search G positives 5 [2095165,1735844,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node735 : search G positives 5 [235466,1735844,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node736 : search G positives 5 [235466,1735844,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node737 : search G positives 5 [512,1735844,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node738 : search G positives 5 [1722338,1735844,63,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node739 : search G positives 5 [1722338,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node740 : search G positives 4 [1722338,1735844,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node741 : search G positives 4 [2097088,1722338,1735844,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node742 : search G positives 4 [860735,1722338,1735844,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node743 : search G positives 4 [860735,1722338,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node744 : search G positives 4 [1824746,1722338,1735844,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node745 : search G positives 4 [1863415,1722338,1735844,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node746 : search G positives 4 [1028888,1722338,1735844,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node747 : search G positives 4 [1028888,1722338,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node748 : search G positives 4 [524800,1722338,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node749 : search G positives 4 [2064052,1722338,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node750 : search G positives 4 [1236463,1722338,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node751 : search G positives 5 [1722338,1735844,63,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [1722338,1735844,63,233736,860688] = [[1722338,1735844,63,233736,860688],[374813,1735844,63,233736,860688],[374813,1735844,63,233736,860688],[374813,1735844,63,233736,860688],[361307,1722338,63,233736,860688],[361307,1722338,63,233736,860688],[361307,1722338,63,233736,860688],[2097088,1722338,1735844,233736,860688],[2097088,1722338,1735844,233736,860688],[2097088,1722338,1735844,233736,860688],[860735,1722338,1735844,233736,860688],[860735,1722338,1735844,63,233736],[1824746,1722338,1735844,63,860688],[1863415,1722338,1735844,63,860688],[1863415,1722338,1735844,63,860688],[1863415,1722338,1735844,63,860688],[1028888,1722338,1735844,63,860688],[1028888,1722338,1735844,63,233736],[524800,1722338,1735844,63,233736],[2064052,1722338,1735844,63,233736],[1236463,1722338,1735844,63,233736],[1236463,1722338,1735844,63,233736],[1236463,1722338,1735844,63,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node740,node528,node527,node741,node742,node743,node744,node745,node746,node747,node748,node749,node750]
set_option maxHeartbeats 4000000 in
theorem node752 : search G positives 5 [1863415,1735844,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node753 : search G positives 5 [1028888,1735844,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node754 : search G positives 5 [1028888,1735844,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node755 : search G positives 5 [131072,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node756 : search G positives 5 [1824040,1735844,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node757 : search G positives 5 [2064052,1735844,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node758 : search G positives 5 [1236463,1735844,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node759 : search G positives 5 [2057776,1735844,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node760 : search G positives 5 [2057776,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node761 : search G positives 4 [2057776,1735844,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node762 : search G positives 4 [39375,1735844,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node763 : search G positives 4 [361307,2057776,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node764 : search G positives 4 [2057791,1735844,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node765 : search G positives 4 [2097088,2057776,1735844,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node766 : search G positives 4 [1736678,2057776,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node767 : search G positives 4 [2095165,2057776,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node768 : search G positives 4 [235466,2057776,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node769 : search G positives 4 [235466,2057776,1735844,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node770 : search G positives 4 [2094904,2057776,1735844,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node771 : search G positives 4 [1863415,2057776,1735844,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node772 : search G positives 5 [2057776,1735844,63,1986,233736]=false := by
  apply branches
  have cut : frontier G positives 3 [2057776,1735844,63,1986,233736] = [[2057776,1735844,63,1986,233736],[39375,1735844,63,1986,233736],[39375,1735844,63,1986,233736],[39375,1735844,63,1986,233736],[361307,2057776,63,1986,233736],[361307,2057776,63,1986,233736],[361307,2057776,63,1986,233736],[2057791,1735844,63,1986,233736],[2097088,2057776,1735844,1986,233736],[2097088,2057776,1735844,1986,233736],[2097088,2057776,1735844,1986,233736],[1736678,2057776,1735844,63,233736],[2095165,2057776,1735844,63,233736],[2095165,2057776,1735844,63,233736],[2095165,2057776,1735844,63,233736],[235466,2057776,1735844,63,233736],[235466,2057776,1735844,63,1986],[2094904,2057776,1735844,63,1986],[1863415,2057776,1735844,63,1986],[1863415,2057776,1735844,63,1986],[1863415,2057776,1735844,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node761,node762,node763,node764,node765,node766,node767,node768,node769,node770,node771]
set_option maxHeartbeats 4000000 in
theorem node773 : search G positives 5 [375775,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node774 : search G positives 6 [1735844,63,1986,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [1735844,63,1986,233736,860688,1721376] = [[1735844,63,1986,233736,860688,1721376],[361307,63,1986,233736,860688,1721376],[361307,63,1986,233736,860688,1721376],[361307,63,1986,233736,860688,1721376],[2097088,1735844,1986,233736,860688,1721376],[2097088,1735844,1986,233736,860688,1721376],[2097088,1735844,1986,233736,860688,1721376],[860735,1735844,1986,233736,860688,1721376],[860735,1735844,63,1986,233736,1721376],[1721407,1735844,63,1986,233736,860688],[1736678,1735844,63,233736,860688,1721376],[1736678,63,1986,233736,860688,1721376],[2095165,1735844,63,233736,860688,1721376],[2095165,1735844,63,233736,860688,1721376],[2095165,1735844,63,233736,860688,1721376],[235466,1735844,63,233736,860688,1721376],[235466,1735844,63,1986,860688,1721376],[512,1735844,63,1986,233736,1721376],[1722338,1735844,63,233736,860688,1721376],[1722338,1735844,63,1986,233736,860688],[1722338,1735844,63,233736,860688],[1863415,1735844,63,1986,860688,1721376],[1863415,1735844,63,1986,860688,1721376],[1863415,1735844,63,1986,860688,1721376],[1028888,1735844,63,1986,860688,1721376],[1028888,1735844,63,1986,233736,1721376],[131072,1735844,63,1986,233736,860688],[1824040,1735844,63,1986,860688,1721376],[2064052,1735844,63,1986,233736,1721376],[2064052,63,1986,233736,860688,1721376],[1236463,1735844,63,1986,233736,1721376],[1236463,1735844,63,1986,233736,1721376],[1236463,1735844,63,1986,233736,1721376],[2057776,1735844,63,1986,233736,1721376],[2057776,1735844,63,1986,233736,860688],[2057776,1735844,63,1986,233736],[375775,1735844,63,1986,233736,860688],[375775,1735844,63,1986,233736,860688],[375775,1735844,63,1986,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node16,node728,node729,node730,node731,node732,node733,node306,node734,node735,node736,node737,node738,node739,node751,node752,node753,node754,node755,node756,node757,node665,node758,node759,node760,node772,node773]
set_option maxHeartbeats 4000000 in
theorem node775 : search G positives 5 [361307,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node776 : search G positives 5 [36,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node777 : search G positives 5 [2097088,1735844,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node778 : search G positives 5 [30911,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node779 : search G positives 5 [860735,1735844,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node780 : search G positives 5 [860735,1735844,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node781 : search G positives 5 [1736678,1735844,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node782 : search G positives 5 [2095165,1735844,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node783 : search G positives 5 [32710,1735844,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node784 : search G positives 5 [32710,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node785 : search G positives 4 [32710,1735844,63,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node786 : search G positives 4 [8704,32710,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node787 : search G positives 4 [2097088,32710,1735844,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node788 : search G positives 4 [860735,32710,1735844,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node789 : search G positives 4 [860735,32710,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node790 : search G positives 4 [1863415,32710,1735844,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node791 : search G positives 4 [1028888,32710,1735844,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node792 : search G positives 4 [1028888,32710,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node793 : search G positives 4 [2064052,32710,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node794 : search G positives 4 [1236463,32710,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node795 : search G positives 5 [32710,1735844,63,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [32710,1735844,63,233736,860688] = [[32710,1735844,63,233736,860688],[2064441,1735844,63,233736,860688],[2064441,1735844,63,233736,860688],[2064441,1735844,63,233736,860688],[8704,32710,1735844,63,233736],[361307,32710,63,233736,860688],[361307,32710,63,233736,860688],[361307,32710,63,233736,860688],[2097088,32710,1735844,233736,860688],[2097088,32710,1735844,233736,860688],[2097088,32710,1735844,233736,860688],[860735,32710,1735844,233736,860688],[860735,32710,1735844,63,233736],[1863415,32710,1735844,63,860688],[1863415,32710,1735844,63,860688],[1863415,32710,1735844,63,860688],[1028888,32710,1735844,63,860688],[1028888,32710,1735844,63,233736],[2064052,32710,1735844,63,233736],[1236463,32710,1735844,63,233736],[1236463,32710,1735844,63,233736],[1236463,32710,1735844,63,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node785,node282,node786,node281,node787,node788,node789,node790,node791,node792,node793,node794]
set_option maxHeartbeats 4000000 in
theorem node796 : search G positives 5 [235466,1735844,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node797 : search G positives 5 [235466,1735844,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node798 : search G positives 5 [512,1735844,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node799 : search G positives 5 [2066299,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node800 : search G positives 5 [4096,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node801 : search G positives 5 [883348,1735844,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node802 : search G positives 5 [883348,1735844,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node803 : search G positives 4 [883348,1735844,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node804 : search G positives 4 [2097088,883348,1735844,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node805 : search G positives 4 [1736678,883348,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node806 : search G positives 4 [2095165,883348,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node807 : search G positives 4 [235466,883348,1735844,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node808 : search G positives 4 [235466,883348,1735844,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node809 : search G positives 4 [1863415,883348,1735844,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node810 : search G positives 5 [883348,1735844,63,1986,233736]=false := by
  apply branches
  have cut : frontier G positives 3 [883348,1735844,63,1986,233736] = [[883348,1735844,63,1986,233736],[1213803,1735844,63,1986,233736],[1213803,1735844,63,1986,233736],[1213803,1735844,63,1986,233736],[361307,883348,63,1986,233736],[361307,883348,63,1986,233736],[361307,883348,63,1986,233736],[883391,1735844,63,1986,233736],[2097088,883348,1735844,1986,233736],[2097088,883348,1735844,1986,233736],[2097088,883348,1735844,1986,233736],[1736678,883348,1735844,63,233736],[2095165,883348,1735844,63,233736],[2095165,883348,1735844,63,233736],[2095165,883348,1735844,63,233736],[235466,883348,1735844,63,233736],[235466,883348,1735844,63,1986],[1863415,883348,1735844,63,1986],[1863415,883348,1735844,63,1986],[1863415,883348,1735844,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node803,node711,node710,node712,node804,node805,node806,node807,node808,node809]
set_option maxHeartbeats 4000000 in
theorem node811 : search G positives 5 [1834412,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node812 : search G positives 5 [1863415,1735844,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node813 : search G positives 5 [1028888,1735844,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node814 : search G positives 5 [1028888,1735844,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node815 : search G positives 5 [2064052,1735844,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node816 : search G positives 5 [2064052,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node817 : search G positives 5 [1236463,1735844,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node818 : search G positives 6 [1735844,63,1986,30852,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 4 [1735844,63,1986,30852,233736,860688] = [[1735844,63,1986,30852,233736,860688],[361307,63,1986,30852,233736,860688],[361307,63,1986,30852,233736,860688],[361307,63,1986,30852,233736,860688],[36,63,1986,30852,233736,860688],[2097088,1735844,1986,30852,233736,860688],[2097088,1735844,1986,30852,233736,860688],[2097088,1735844,1986,30852,233736,860688],[30911,1735844,63,1986,233736,860688],[860735,1735844,1986,30852,233736,860688],[860735,1735844,63,1986,30852,233736],[1736678,1735844,63,30852,233736,860688],[1736678,63,1986,30852,233736,860688],[2095165,1735844,63,30852,233736,860688],[2095165,1735844,63,30852,233736,860688],[2095165,1735844,63,30852,233736,860688],[32710,1735844,63,30852,233736,860688],[32710,1735844,63,1986,233736,860688],[32710,1735844,63,233736,860688],[235466,1735844,63,30852,233736,860688],[235466,1735844,63,1986,30852,860688],[512,1735844,63,1986,30852,233736],[2066299,1735844,63,1986,233736,860688],[2066299,1735844,63,1986,233736,860688],[2066299,1735844,63,1986,233736,860688],[4096,1735844,63,1986,233736,860688],[883348,1735844,63,1986,233736,860688],[883348,1735844,63,1986,30852,233736],[883348,1735844,63,1986,233736],[1834412,63,1986,30852,233736,860688],[1863415,1735844,63,1986,30852,860688],[1863415,1735844,63,1986,30852,860688],[1863415,1735844,63,1986,30852,860688],[1028888,1735844,63,1986,30852,860688],[1028888,1735844,63,1986,30852,233736],[2064052,1735844,63,1986,30852,233736],[2064052,63,1986,30852,233736,860688],[1236463,1735844,63,1986,30852,233736],[1236463,1735844,63,1986,30852,233736],[1236463,1735844,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node17,node775,node776,node777,node778,node779,node780,node781,node261,node782,node783,node784,node795,node796,node797,node798,node799,node800,node801,node802,node810,node811,node812,node813,node814,node815,node816,node817]
set_option maxHeartbeats 4000000 in
theorem node819 : search G positives 6 [1863415,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node820 : search G positives 5 [233736,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node821 : search G positives 5 [2097088,1863415,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node822 : search G positives 5 [860735,1863415,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node823 : search G positives 5 [860735,1863415,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node824 : search G positives 5 [32,1863415,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node825 : search G positives 5 [1730,1863415,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node826 : search G positives 5 [1863671,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node827 : search G positives 5 [2095165,1863415,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node828 : search G positives 5 [32710,1863415,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node829 : search G positives 5 [32710,1863415,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node830 : search G positives 5 [512,1863415,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node831 : search G positives 5 [1722338,1863415,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node832 : search G positives 5 [1722338,1863415,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node833 : search G positives 5 [2066299,1863415,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node834 : search G positives 5 [883348,1863415,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node835 : search G positives 5 [883348,1863415,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node836 : search G positives 5 [1735844,1863415,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node837 : search G positives 5 [1735844,1863415,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node838 : search G positives 5 [795152,1863415,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node839 : search G positives 5 [1928951,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node840 : search G positives 5 [1236463,1863415,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node841 : search G positives 5 [2057776,1863415,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node842 : search G positives 5 [2057776,1863415,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node843 : search G positives 5 [1590304,1863415,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node844 : search G positives 5 [1994487,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node845 : search G positives 5 [375775,1863415,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node846 : search G positives 6 [1863415,63,1986,30852,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [1863415,63,1986,30852,860688,1721376] = [[1863415,63,1986,30852,860688,1721376],[233736,63,1986,30852,860688,1721376],[233736,63,1986,30852,860688,1721376],[233736,63,1986,30852,860688,1721376],[2097088,1863415,1986,30852,860688,1721376],[2097088,1863415,1986,30852,860688,1721376],[2097088,1863415,1986,30852,860688,1721376],[860735,1863415,1986,30852,860688,1721376],[860735,1863415,63,1986,30852,1721376],[32,1863415,63,1986,30852,860688],[1730,1863415,63,30852,860688,1721376],[1863671,63,1986,30852,860688,1721376],[2095165,1863415,63,30852,860688,1721376],[2095165,1863415,63,30852,860688,1721376],[2095165,1863415,63,30852,860688,1721376],[32710,1863415,63,30852,860688,1721376],[32710,1863415,63,1986,860688,1721376],[512,1863415,63,1986,30852,1721376],[1722338,1863415,63,30852,860688,1721376],[1722338,1863415,63,1986,30852,860688],[2066299,1863415,63,1986,860688,1721376],[2066299,1863415,63,1986,860688,1721376],[2066299,1863415,63,1986,860688,1721376],[883348,1863415,63,1986,860688,1721376],[883348,1863415,63,1986,30852,1721376],[1735844,1863415,63,1986,860688,1721376],[1735844,1863415,63,1986,30852,860688],[795152,1863415,63,1986,30852,1721376],[1928951,63,1986,30852,860688,1721376],[1236463,1863415,63,1986,30852,1721376],[1236463,1863415,63,1986,30852,1721376],[1236463,1863415,63,1986,30852,1721376],[2057776,1863415,63,1986,30852,1721376],[2057776,1863415,63,1986,30852,860688],[1590304,1863415,63,1986,30852,860688],[1994487,63,1986,30852,860688,1721376],[375775,1863415,63,1986,30852,860688],[375775,1863415,63,1986,30852,860688],[375775,1863415,63,1986,30852,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node18,node820,node821,node822,node823,node824,node825,node826,node827,node828,node829,node830,node831,node832,node833,node834,node835,node836,node837,node838,node839,node840,node841,node842,node843,node844,node845]
set_option maxHeartbeats 4000000 in
theorem node847 : search G positives 6 [65536,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node848 : search G positives 6 [1028888,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node849 : search G positives 5 [1068263,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node850 : search G positives 5 [2094904,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node851 : search G positives 5 [2094904,1028888,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node852 : search G positives 5 [2097088,1028888,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node853 : search G positives 5 [860735,1028888,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node854 : search G positives 5 [32,1028888,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node855 : search G positives 5 [2095165,1028888,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node856 : search G positives 5 [32710,1028888,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node857 : search G positives 5 [32710,1028888,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node858 : search G positives 5 [1722338,1028888,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node859 : search G positives 5 [1722338,1028888,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node860 : search G positives 5 [2066299,1028888,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node861 : search G positives 5 [883348,1028888,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node862 : search G positives 5 [1735844,1028888,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node863 : search G positives 5 [1735844,1028888,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node864 : search G positives 5 [1236463,1028888,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node865 : search G positives 5 [2057776,1028888,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node866 : search G positives 5 [2057776,1028888,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node867 : search G positives 4 [2057776,1028888,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node868 : search G positives 4 [39375,1028888,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node869 : search G positives 4 [1068263,2057776,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node870 : search G positives 4 [2097088,2057776,1028888,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node871 : search G positives 4 [2095165,2057776,1028888,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node872 : search G positives 4 [32710,2057776,1028888,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node873 : search G positives 4 [32710,2057776,1028888,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node874 : search G positives 4 [2064052,2057776,1028888,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node875 : search G positives 4 [2066299,2057776,1028888,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node876 : search G positives 5 [2057776,1028888,63,1986,30852]=false := by
  apply branches
  have cut : frontier G positives 3 [2057776,1028888,63,1986,30852] = [[2057776,1028888,63,1986,30852],[39375,1028888,63,1986,30852],[39375,1028888,63,1986,30852],[39375,1028888,63,1986,30852],[1068263,2057776,63,1986,30852],[1068263,2057776,63,1986,30852],[1068263,2057776,63,1986,30852],[2097088,2057776,1028888,1986,30852],[2097088,2057776,1028888,1986,30852],[2097088,2057776,1028888,1986,30852],[2095165,2057776,1028888,63,30852],[2095165,2057776,1028888,63,30852],[2095165,2057776,1028888,63,30852],[32710,2057776,1028888,63,30852],[32710,2057776,1028888,63,1986],[2064052,2057776,1028888,63,1986],[2066299,2057776,1028888,63,1986],[2066299,2057776,1028888,63,1986],[2066299,2057776,1028888,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node867,node868,node869,node870,node871,node872,node873,node874,node875]
set_option maxHeartbeats 4000000 in
theorem node877 : search G positives 5 [375775,1028888,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node878 : search G positives 6 [1028888,63,1986,30852,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [1028888,63,1986,30852,860688,1721376] = [[1028888,63,1986,30852,860688,1721376],[1068263,63,1986,30852,860688,1721376],[1068263,63,1986,30852,860688,1721376],[1068263,63,1986,30852,860688,1721376],[2094904,63,1986,30852,860688,1721376],[2094904,1028888,63,1986,30852,860688],[2097088,1028888,1986,30852,860688,1721376],[2097088,1028888,1986,30852,860688,1721376],[2097088,1028888,1986,30852,860688,1721376],[860735,1028888,1986,30852,860688,1721376],[32,1028888,63,1986,30852,860688],[1030106,63,1986,30852,860688,1721376],[2095165,1028888,63,30852,860688,1721376],[2095165,1028888,63,30852,860688,1721376],[2095165,1028888,63,30852,860688,1721376],[32710,1028888,63,30852,860688,1721376],[32710,1028888,63,1986,860688,1721376],[1722338,1028888,63,30852,860688,1721376],[1722338,1028888,63,1986,30852,860688],[2066299,1028888,63,1986,860688,1721376],[2066299,1028888,63,1986,860688,1721376],[2066299,1028888,63,1986,860688,1721376],[883348,1028888,63,1986,860688,1721376],[1735844,1028888,63,1986,860688,1721376],[1735844,1028888,63,1986,30852,860688],[1236463,1028888,63,1986,30852,1721376],[1236463,1028888,63,1986,30852,1721376],[1236463,1028888,63,1986,30852,1721376],[2057776,1028888,63,1986,30852,1721376],[2057776,1028888,63,1986,30852,860688],[2057776,1028888,63,1986,30852],[375775,1028888,63,1986,30852,860688],[375775,1028888,63,1986,30852,860688],[375775,1028888,63,1986,30852,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node19,node849,node850,node851,node852,node853,node854,node387,node855,node856,node857,node858,node859,node860,node861,node862,node863,node864,node865,node866,node876,node877]
set_option maxHeartbeats 4000000 in
theorem node879 : search G positives 5 [1068263,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node880 : search G positives 5 [2094904,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node881 : search G positives 5 [2094904,1028888,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node882 : search G positives 5 [2097088,1028888,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node883 : search G positives 5 [32,1028888,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node884 : search G positives 5 [768,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node885 : search G positives 5 [2095165,1028888,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node886 : search G positives 5 [32710,1028888,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node887 : search G positives 5 [32710,1028888,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node888 : search G positives 5 [235466,1028888,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node889 : search G positives 5 [1722338,1028888,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node890 : search G positives 5 [1722338,1028888,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node891 : search G positives 5 [2066299,1028888,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node892 : search G positives 5 [1735844,1028888,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node893 : search G positives 5 [1735844,1028888,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node894 : search G positives 5 [1863415,1028888,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node895 : search G positives 5 [1824040,1028888,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node896 : search G positives 5 [1824040,1028888,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node897 : search G positives 4 [1824040,1028888,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node898 : search G positives 4 [273111,1028888,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node899 : search G positives 4 [1068263,1824040,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node900 : search G positives 4 [1028927,1824040,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node901 : search G positives 4 [2097088,1824040,1028888,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node902 : search G positives 4 [1824746,1824040,1028888,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node903 : search G positives 4 [2095165,1824040,1028888,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node904 : search G positives 4 [32710,1824040,1028888,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node905 : search G positives 4 [32710,1824040,1028888,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node906 : search G positives 4 [2066299,1824040,1028888,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node907 : search G positives 5 [1824040,1028888,63,1986,30852]=false := by
  apply branches
  have cut : frontier G positives 3 [1824040,1028888,63,1986,30852] = [[1824040,1028888,63,1986,30852],[273111,1028888,63,1986,30852],[273111,1028888,63,1986,30852],[273111,1028888,63,1986,30852],[1068263,1824040,63,1986,30852],[1068263,1824040,63,1986,30852],[1068263,1824040,63,1986,30852],[1028927,1824040,63,1986,30852],[2097088,1824040,1028888,1986,30852],[2097088,1824040,1028888,1986,30852],[2097088,1824040,1028888,1986,30852],[1824746,1824040,1028888,63,30852],[2095165,1824040,1028888,63,30852],[2095165,1824040,1028888,63,30852],[2095165,1824040,1028888,63,30852],[32710,1824040,1028888,63,30852],[32710,1824040,1028888,63,1986],[2066299,1824040,1028888,63,1986],[2066299,1824040,1028888,63,1986],[2066299,1824040,1028888,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node897,node898,node899,node900,node901,node902,node903,node904,node905,node906]
set_option maxHeartbeats 4000000 in
theorem node908 : search G positives 5 [375775,1028888,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node909 : search G positives 6 [1028888,63,1986,30852,233736,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [1028888,63,1986,30852,233736,1721376] = [[1028888,63,1986,30852,233736,1721376],[1068263,63,1986,30852,233736,1721376],[1068263,63,1986,30852,233736,1721376],[1068263,63,1986,30852,233736,1721376],[2094904,63,1986,30852,233736,1721376],[2094904,1028888,63,1986,30852,233736],[1028927,63,1986,30852,233736,1721376],[2097088,1028888,1986,30852,233736,1721376],[2097088,1028888,1986,30852,233736,1721376],[2097088,1028888,1986,30852,233736,1721376],[32,1028888,63,1986,30852,233736],[768,63,1986,30852,233736,1721376],[2095165,1028888,63,30852,233736,1721376],[2095165,1028888,63,30852,233736,1721376],[2095165,1028888,63,30852,233736,1721376],[32710,1028888,63,30852,233736,1721376],[32710,1028888,63,1986,233736,1721376],[235466,1028888,63,30852,233736,1721376],[1722338,1028888,63,30852,233736,1721376],[1722338,1028888,63,1986,30852,233736],[1047452,63,1986,30852,233736,1721376],[2066299,1028888,63,1986,233736,1721376],[2066299,1028888,63,1986,233736,1721376],[2066299,1028888,63,1986,233736,1721376],[1735844,1028888,63,1986,233736,1721376],[1735844,1028888,63,1986,30852,233736],[1863415,1028888,63,1986,30852,1721376],[1863415,1028888,63,1986,30852,1721376],[1863415,1028888,63,1986,30852,1721376],[1824040,1028888,63,1986,30852,1721376],[1824040,1028888,63,1986,30852,233736],[1824040,1028888,63,1986,30852],[375775,1028888,63,1986,30852,233736],[375775,1028888,63,1986,30852,233736],[375775,1028888,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node20,node879,node880,node881,node76,node882,node883,node884,node885,node886,node887,node888,node889,node890,node720,node891,node892,node893,node894,node895,node896,node907,node908]
set_option maxHeartbeats 4000000 in
theorem node910 : search G positives 6 [131072,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node911 : search G positives 6 [1824040,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node912 : search G positives 5 [273111,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node913 : search G positives 5 [2097088,1824040,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node914 : search G positives 5 [860735,1824040,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node915 : search G positives 5 [860735,1824040,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node916 : search G positives 5 [1721407,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node917 : search G positives 5 [1824746,1824040,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node918 : search G positives 5 [2095165,1824040,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node919 : search G positives 5 [32710,1824040,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node920 : search G positives 5 [32710,1824040,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node921 : search G positives 5 [512,1824040,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node922 : search G positives 5 [1722338,1824040,63,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node923 : search G positives 5 [1722338,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node924 : search G positives 4 [1722338,1824040,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node925 : search G positives 4 [2097088,1722338,1824040,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node926 : search G positives 4 [860735,1722338,1824040,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node927 : search G positives 4 [860735,1722338,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node928 : search G positives 4 [1736678,1722338,1824040,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node929 : search G positives 4 [2066299,1722338,1824040,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node930 : search G positives 4 [883348,1722338,1824040,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node931 : search G positives 4 [883348,1722338,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node932 : search G positives 4 [524800,1722338,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node933 : search G positives 4 [2094904,1722338,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node934 : search G positives 4 [1236463,1722338,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node935 : search G positives 5 [1722338,1824040,63,30852,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [1722338,1824040,63,30852,860688] = [[1722338,1824040,63,30852,860688],[374813,1824040,63,30852,860688],[374813,1824040,63,30852,860688],[374813,1824040,63,30852,860688],[273111,1722338,63,30852,860688],[273111,1722338,63,30852,860688],[273111,1722338,63,30852,860688],[2097088,1722338,1824040,30852,860688],[2097088,1722338,1824040,30852,860688],[2097088,1722338,1824040,30852,860688],[860735,1722338,1824040,30852,860688],[860735,1722338,1824040,63,30852],[1736678,1722338,1824040,63,860688],[2066299,1722338,1824040,63,860688],[2066299,1722338,1824040,63,860688],[2066299,1722338,1824040,63,860688],[883348,1722338,1824040,63,860688],[883348,1722338,1824040,63,30852],[524800,1722338,1824040,63,30852],[2094904,1722338,1824040,63,30852],[1236463,1722338,1824040,63,30852],[1236463,1722338,1824040,63,30852],[1236463,1722338,1824040,63,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node924,node548,node547,node925,node926,node927,node928,node929,node930,node931,node932,node933,node934]
set_option maxHeartbeats 4000000 in
theorem node936 : search G positives 5 [2066299,1824040,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node937 : search G positives 5 [883348,1824040,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node938 : search G positives 5 [883348,1824040,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node939 : search G positives 5 [16384,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node940 : search G positives 5 [1735844,1824040,63,1986,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node941 : search G positives 5 [2094904,1824040,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node942 : search G positives 5 [1236463,1824040,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node943 : search G positives 5 [2057776,1824040,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node944 : search G positives 5 [2057776,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node945 : search G positives 4 [2057776,1824040,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node946 : search G positives 4 [39375,1824040,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node947 : search G positives 4 [273111,2057776,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node948 : search G positives 4 [2057791,1824040,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node949 : search G positives 4 [2097088,2057776,1824040,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node950 : search G positives 4 [1824746,2057776,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node951 : search G positives 4 [2095165,2057776,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node952 : search G positives 4 [32710,2057776,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node953 : search G positives 4 [32710,2057776,1824040,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node954 : search G positives 4 [2064052,2057776,1824040,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node955 : search G positives 4 [2066299,2057776,1824040,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node956 : search G positives 5 [2057776,1824040,63,1986,30852]=false := by
  apply branches
  have cut : frontier G positives 3 [2057776,1824040,63,1986,30852] = [[2057776,1824040,63,1986,30852],[39375,1824040,63,1986,30852],[39375,1824040,63,1986,30852],[39375,1824040,63,1986,30852],[273111,2057776,63,1986,30852],[273111,2057776,63,1986,30852],[273111,2057776,63,1986,30852],[2057791,1824040,63,1986,30852],[2097088,2057776,1824040,1986,30852],[2097088,2057776,1824040,1986,30852],[2097088,2057776,1824040,1986,30852],[1824746,2057776,1824040,63,30852],[2095165,2057776,1824040,63,30852],[2095165,2057776,1824040,63,30852],[2095165,2057776,1824040,63,30852],[32710,2057776,1824040,63,30852],[32710,2057776,1824040,63,1986],[2064052,2057776,1824040,63,1986],[2066299,2057776,1824040,63,1986],[2066299,2057776,1824040,63,1986],[2066299,2057776,1824040,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node945,node946,node947,node948,node949,node950,node951,node952,node953,node954,node955]
set_option maxHeartbeats 4000000 in
theorem node957 : search G positives 5 [375775,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node958 : search G positives 6 [1824040,63,1986,30852,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [1824040,63,1986,30852,860688,1721376] = [[1824040,63,1986,30852,860688,1721376],[273111,63,1986,30852,860688,1721376],[273111,63,1986,30852,860688,1721376],[273111,63,1986,30852,860688,1721376],[2097088,1824040,1986,30852,860688,1721376],[2097088,1824040,1986,30852,860688,1721376],[2097088,1824040,1986,30852,860688,1721376],[860735,1824040,1986,30852,860688,1721376],[860735,1824040,63,1986,30852,1721376],[1721407,1824040,63,1986,30852,860688],[1824746,1824040,63,30852,860688,1721376],[1824746,63,1986,30852,860688,1721376],[2095165,1824040,63,30852,860688,1721376],[2095165,1824040,63,30852,860688,1721376],[2095165,1824040,63,30852,860688,1721376],[32710,1824040,63,30852,860688,1721376],[32710,1824040,63,1986,860688,1721376],[512,1824040,63,1986,30852,1721376],[1722338,1824040,63,30852,860688,1721376],[1722338,1824040,63,1986,30852,860688],[1722338,1824040,63,30852,860688],[2066299,1824040,63,1986,860688,1721376],[2066299,1824040,63,1986,860688,1721376],[2066299,1824040,63,1986,860688,1721376],[883348,1824040,63,1986,860688,1721376],[883348,1824040,63,1986,30852,1721376],[16384,1824040,63,1986,30852,860688],[1735844,1824040,63,1986,860688,1721376],[2094904,1824040,63,1986,30852,1721376],[2094904,63,1986,30852,860688,1721376],[1236463,1824040,63,1986,30852,1721376],[1236463,1824040,63,1986,30852,1721376],[1236463,1824040,63,1986,30852,1721376],[2057776,1824040,63,1986,30852,1721376],[2057776,1824040,63,1986,30852,860688],[2057776,1824040,63,1986,30852],[375775,1824040,63,1986,30852,860688],[375775,1824040,63,1986,30852,860688],[375775,1824040,63,1986,30852,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node21,node912,node913,node914,node915,node916,node917,node388,node918,node919,node920,node921,node922,node923,node935,node936,node937,node938,node939,node940,node941,node850,node942,node943,node944,node956,node957]
set_option maxHeartbeats 4000000 in
theorem node959 : search G positives 5 [273111,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node960 : search G positives 5 [40,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node961 : search G positives 5 [2097088,1824040,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node962 : search G positives 5 [233791,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node963 : search G positives 5 [860735,1824040,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node964 : search G positives 5 [860735,1824040,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node965 : search G positives 5 [1824746,1824040,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node966 : search G positives 5 [2095165,1824040,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node967 : search G positives 5 [32710,1824040,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node968 : search G positives 5 [32710,1824040,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node969 : search G positives 5 [235466,1824040,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node970 : search G positives 5 [235466,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node971 : search G positives 4 [235466,1824040,63,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node972 : search G positives 4 [66048,235466,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node973 : search G positives 4 [2097088,235466,1824040,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node974 : search G positives 4 [860735,235466,1824040,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node975 : search G positives 4 [860735,235466,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node976 : search G positives 4 [2066299,235466,1824040,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node977 : search G positives 4 [883348,235466,1824040,63,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node978 : search G positives 4 [883348,235466,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node979 : search G positives 4 [2094904,235466,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node980 : search G positives 4 [1236463,235466,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node981 : search G positives 5 [235466,1824040,63,30852,860688]=false := by
  apply branches
  have cut : frontier G positives 3 [235466,1824040,63,30852,860688] = [[235466,1824040,63,30852,860688],[1861685,1824040,63,30852,860688],[1861685,1824040,63,30852,860688],[1861685,1824040,63,30852,860688],[66048,235466,1824040,63,30852],[273111,235466,63,30852,860688],[273111,235466,63,30852,860688],[273111,235466,63,30852,860688],[2097088,235466,1824040,30852,860688],[2097088,235466,1824040,30852,860688],[2097088,235466,1824040,30852,860688],[860735,235466,1824040,30852,860688],[860735,235466,1824040,63,30852],[2066299,235466,1824040,63,860688],[2066299,235466,1824040,63,860688],[2066299,235466,1824040,63,860688],[883348,235466,1824040,63,860688],[883348,235466,1824040,63,30852],[2094904,235466,1824040,63,30852],[1236463,235466,1824040,63,30852],[1236463,235466,1824040,63,30852],[1236463,235466,1824040,63,30852]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node971,node369,node972,node368,node973,node974,node975,node976,node977,node978,node979,node980]
set_option maxHeartbeats 4000000 in
theorem node982 : search G positives 5 [512,1824040,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node983 : search G positives 5 [2066299,1824040,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node984 : search G positives 5 [4096,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node985 : search G positives 5 [883348,1824040,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node986 : search G positives 5 [883348,1824040,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node987 : search G positives 5 [1863415,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node988 : search G positives 5 [1028888,1824040,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node989 : search G positives 5 [1028888,1824040,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node990 : search G positives 4 [1028888,1824040,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node991 : search G positives 4 [2097088,1028888,1824040,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node992 : search G positives 4 [1824746,1028888,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node993 : search G positives 4 [2095165,1028888,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node994 : search G positives 4 [32710,1028888,1824040,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node995 : search G positives 4 [32710,1028888,1824040,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node996 : search G positives 4 [2066299,1028888,1824040,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node997 : search G positives 5 [1028888,1824040,63,1986,30852]=false := by
  apply branches
  have cut : frontier G positives 3 [1028888,1824040,63,1986,30852] = [[1028888,1824040,63,1986,30852],[1068263,1824040,63,1986,30852],[1068263,1824040,63,1986,30852],[1068263,1824040,63,1986,30852],[273111,1028888,63,1986,30852],[273111,1028888,63,1986,30852],[273111,1028888,63,1986,30852],[1028927,1824040,63,1986,30852],[2097088,1028888,1824040,1986,30852],[2097088,1028888,1824040,1986,30852],[2097088,1028888,1824040,1986,30852],[1824746,1028888,1824040,63,30852],[2095165,1028888,1824040,63,30852],[2095165,1028888,1824040,63,30852],[2095165,1028888,1824040,63,30852],[32710,1028888,1824040,63,30852],[32710,1028888,1824040,63,1986],[2066299,1028888,1824040,63,1986],[2066299,1028888,1824040,63,1986],[2066299,1028888,1824040,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node990,node899,node898,node900,node991,node992,node993,node994,node995,node996]
set_option maxHeartbeats 4000000 in
theorem node998 : search G positives 5 [2094904,1824040,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node999 : search G positives 5 [2094904,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1000 : search G positives 5 [1236463,1824040,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1001 : search G positives 6 [1824040,63,1986,30852,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 4 [1824040,63,1986,30852,233736,860688] = [[1824040,63,1986,30852,233736,860688],[273111,63,1986,30852,233736,860688],[273111,63,1986,30852,233736,860688],[273111,63,1986,30852,233736,860688],[40,63,1986,30852,233736,860688],[2097088,1824040,1986,30852,233736,860688],[2097088,1824040,1986,30852,233736,860688],[2097088,1824040,1986,30852,233736,860688],[233791,1824040,63,1986,30852,860688],[860735,1824040,1986,30852,233736,860688],[860735,1824040,63,1986,30852,233736],[1824746,1824040,63,30852,233736,860688],[1824746,63,1986,30852,233736,860688],[2095165,1824040,63,30852,233736,860688],[2095165,1824040,63,30852,233736,860688],[2095165,1824040,63,30852,233736,860688],[32710,1824040,63,30852,233736,860688],[32710,1824040,63,1986,233736,860688],[235466,1824040,63,30852,233736,860688],[235466,1824040,63,1986,30852,860688],[235466,1824040,63,30852,860688],[512,1824040,63,1986,30852,233736],[1834412,63,1986,30852,233736,860688],[2066299,1824040,63,1986,233736,860688],[2066299,1824040,63,1986,233736,860688],[2066299,1824040,63,1986,233736,860688],[4096,1824040,63,1986,30852,860688],[883348,1824040,63,1986,233736,860688],[883348,1824040,63,1986,30852,233736],[1863415,1824040,63,1986,30852,860688],[1863415,1824040,63,1986,30852,860688],[1863415,1824040,63,1986,30852,860688],[1028888,1824040,63,1986,30852,860688],[1028888,1824040,63,1986,30852,233736],[1028888,1824040,63,1986,30852],[2094904,1824040,63,1986,30852,233736],[2094904,63,1986,30852,233736,860688],[1236463,1824040,63,1986,30852,233736],[1236463,1824040,63,1986,30852,233736],[1236463,1824040,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node22,node959,node960,node961,node962,node963,node964,node965,node344,node966,node967,node968,node969,node970,node981,node982,node811,node983,node984,node985,node986,node987,node988,node989,node997,node998,node999,node1000]
set_option maxHeartbeats 4000000 in
theorem node1002 : search G positives 6 [1236463,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1003 : search G positives 5 [860688,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1004 : search G positives 5 [1197088,1236463,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1005 : search G positives 5 [1760751,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1006 : search G positives 5 [47,1236463,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1007 : search G positives 5 [1236479,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1008 : search G positives 5 [2097088,1236463,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1009 : search G positives 5 [32,1236463,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1010 : search G positives 5 [1474,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1011 : search G positives 5 [2095165,1236463,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1012 : search G positives 5 [32710,1236463,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1013 : search G positives 5 [32710,1236463,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1014 : search G positives 5 [235466,1236463,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1015 : search G positives 5 [235466,1236463,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1016 : search G positives 5 [1722338,1236463,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1017 : search G positives 5 [1722338,1236463,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1018 : search G positives 5 [22660,1236463,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1019 : search G positives 5 [1244655,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1020 : search G positives 5 [2066299,1236463,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1021 : search G positives 5 [1735844,1236463,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1022 : search G positives 5 [1735844,1236463,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1023 : search G positives 5 [168200,1236463,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1024 : search G positives 5 [1301999,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1025 : search G positives 5 [1863415,1236463,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1026 : search G positives 5 [1824040,1236463,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1027 : search G positives 5 [1824040,1236463,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1028 : search G positives 5 [375775,1236463,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1029 : search G positives 6 [1236463,63,1986,30852,233736,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [1236463,63,1986,30852,233736,1721376] = [[1236463,63,1986,30852,233736,1721376],[860688,63,1986,30852,233736,1721376],[860688,63,1986,30852,233736,1721376],[860688,63,1986,30852,233736,1721376],[1197088,1236463,63,1986,30852,233736],[1760751,63,1986,30852,233736,1721376],[47,1236463,1986,30852,233736,1721376],[1236479,63,1986,30852,233736,1721376],[2097088,1236463,1986,30852,233736,1721376],[2097088,1236463,1986,30852,233736,1721376],[2097088,1236463,1986,30852,233736,1721376],[32,1236463,63,1986,30852,233736],[1474,63,1986,30852,233736,1721376],[2095165,1236463,63,30852,233736,1721376],[2095165,1236463,63,30852,233736,1721376],[2095165,1236463,63,30852,233736,1721376],[32710,1236463,63,30852,233736,1721376],[32710,1236463,63,1986,233736,1721376],[235466,1236463,63,30852,233736,1721376],[235466,1236463,63,1986,30852,1721376],[1722338,1236463,63,30852,233736,1721376],[1722338,1236463,63,1986,30852,233736],[22660,1236463,63,1986,233736,1721376],[1244655,63,1986,30852,233736,1721376],[2066299,1236463,63,1986,233736,1721376],[2066299,1236463,63,1986,233736,1721376],[2066299,1236463,63,1986,233736,1721376],[1735844,1236463,63,1986,233736,1721376],[1735844,1236463,63,1986,30852,233736],[168200,1236463,63,1986,30852,1721376],[1301999,63,1986,30852,233736,1721376],[1863415,1236463,63,1986,30852,1721376],[1863415,1236463,63,1986,30852,1721376],[1863415,1236463,63,1986,30852,1721376],[1824040,1236463,63,1986,30852,1721376],[1824040,1236463,63,1986,30852,233736],[375775,1236463,63,1986,30852,233736],[375775,1236463,63,1986,30852,233736],[375775,1236463,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node23,node1003,node1004,node1005,node1006,node1007,node1008,node1009,node1010,node1011,node1012,node1013,node1014,node1015,node1016,node1017,node1018,node1019,node1020,node1021,node1022,node1023,node1024,node1025,node1026,node1027,node1028]
set_option maxHeartbeats 4000000 in
theorem node1030 : search G positives 6 [524288,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1031 : search G positives 6 [2057776,63,1986,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1032 : search G positives 5 [39375,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1033 : search G positives 5 [2097088,2057776,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1034 : search G positives 5 [1536,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1035 : search G positives 5 [2095165,2057776,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1036 : search G positives 5 [32710,2057776,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1037 : search G positives 5 [32710,2057776,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1038 : search G positives 5 [235466,2057776,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1039 : search G positives 5 [235466,2057776,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1040 : search G positives 5 [1722338,2057776,63,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1041 : search G positives 5 [2064052,2057776,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1042 : search G positives 5 [2066299,2057776,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1043 : search G positives 5 [1735844,2057776,63,1986,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1044 : search G positives 5 [1735844,2057776,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1045 : search G positives 4 [1735844,2057776,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1046 : search G positives 4 [2097088,1735844,2057776,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1047 : search G positives 4 [1736678,1735844,2057776,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1048 : search G positives 4 [2095165,1735844,2057776,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1049 : search G positives 4 [235466,1735844,2057776,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1050 : search G positives 4 [235466,1735844,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1051 : search G positives 4 [2094904,1735844,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1052 : search G positives 4 [1863415,1735844,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1053 : search G positives 5 [1735844,2057776,63,1986,233736]=false := by
  apply branches
  have cut : frontier G positives 3 [1735844,2057776,63,1986,233736] = [[1735844,2057776,63,1986,233736],[361307,2057776,63,1986,233736],[361307,2057776,63,1986,233736],[361307,2057776,63,1986,233736],[39375,1735844,63,1986,233736],[39375,1735844,63,1986,233736],[39375,1735844,63,1986,233736],[2057791,1735844,63,1986,233736],[2097088,1735844,2057776,1986,233736],[2097088,1735844,2057776,1986,233736],[2097088,1735844,2057776,1986,233736],[1736678,1735844,2057776,63,233736],[2095165,1735844,2057776,63,233736],[2095165,1735844,2057776,63,233736],[2095165,1735844,2057776,63,233736],[235466,1735844,2057776,63,233736],[235466,1735844,2057776,63,1986],[2094904,1735844,2057776,63,1986],[1863415,1735844,2057776,63,1986],[1863415,1735844,2057776,63,1986],[1863415,1735844,2057776,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node1045,node763,node762,node764,node1046,node1047,node1048,node1049,node1050,node1051,node1052]
set_option maxHeartbeats 4000000 in
theorem node1054 : search G positives 5 [2094904,2057776,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1055 : search G positives 5 [1863415,2057776,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1056 : search G positives 5 [1824040,2057776,63,1986,30852,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1057 : search G positives 5 [1824040,2057776,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1058 : search G positives 4 [1824040,2057776,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1059 : search G positives 4 [2097088,1824040,2057776,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1060 : search G positives 4 [1824746,1824040,2057776,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1061 : search G positives 4 [2095165,1824040,2057776,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1062 : search G positives 4 [32710,1824040,2057776,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1063 : search G positives 4 [32710,1824040,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1064 : search G positives 4 [2064052,1824040,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1065 : search G positives 4 [2066299,1824040,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1066 : search G positives 5 [1824040,2057776,63,1986,30852]=false := by
  apply branches
  have cut : frontier G positives 3 [1824040,2057776,63,1986,30852] = [[1824040,2057776,63,1986,30852],[273111,2057776,63,1986,30852],[273111,2057776,63,1986,30852],[273111,2057776,63,1986,30852],[39375,1824040,63,1986,30852],[39375,1824040,63,1986,30852],[39375,1824040,63,1986,30852],[2057791,1824040,63,1986,30852],[2097088,1824040,2057776,1986,30852],[2097088,1824040,2057776,1986,30852],[2097088,1824040,2057776,1986,30852],[1824746,1824040,2057776,63,30852],[2095165,1824040,2057776,63,30852],[2095165,1824040,2057776,63,30852],[2095165,1824040,2057776,63,30852],[32710,1824040,2057776,63,30852],[32710,1824040,2057776,63,1986],[2064052,1824040,2057776,63,1986],[2066299,1824040,2057776,63,1986],[2066299,1824040,2057776,63,1986],[2066299,1824040,2057776,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node1058,node947,node946,node948,node1059,node1060,node1061,node1062,node1063,node1064,node1065]
set_option maxHeartbeats 4000000 in
theorem node1067 : search G positives 5 [375775,2057776,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1068 : search G positives 6 [2057776,63,1986,30852,233736,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [2057776,63,1986,30852,233736,1721376] = [[2057776,63,1986,30852,233736,1721376],[39375,63,1986,30852,233736,1721376],[39375,63,1986,30852,233736,1721376],[39375,63,1986,30852,233736,1721376],[2057791,63,1986,30852,233736,1721376],[2097088,2057776,1986,30852,233736,1721376],[2097088,2057776,1986,30852,233736,1721376],[2097088,2057776,1986,30852,233736,1721376],[1536,63,1986,30852,233736,1721376],[2095165,2057776,63,30852,233736,1721376],[2095165,2057776,63,30852,233736,1721376],[2095165,2057776,63,30852,233736,1721376],[32710,2057776,63,30852,233736,1721376],[32710,2057776,63,1986,233736,1721376],[235466,2057776,63,30852,233736,1721376],[235466,2057776,63,1986,30852,1721376],[1722338,2057776,63,30852,233736,1721376],[2064052,2057776,63,1986,233736,1721376],[2064052,63,1986,30852,233736,1721376],[2066299,2057776,63,1986,233736,1721376],[2066299,2057776,63,1986,233736,1721376],[2066299,2057776,63,1986,233736,1721376],[1735844,2057776,63,1986,233736,1721376],[1735844,2057776,63,1986,30852,233736],[1735844,2057776,63,1986,233736],[2094904,2057776,63,1986,30852,1721376],[2094904,63,1986,30852,233736,1721376],[1863415,2057776,63,1986,30852,1721376],[1863415,2057776,63,1986,30852,1721376],[1863415,2057776,63,1986,30852,1721376],[1824040,2057776,63,1986,30852,1721376],[1824040,2057776,63,1986,30852,233736],[1824040,2057776,63,1986,30852],[375775,2057776,63,1986,30852,233736],[375775,2057776,63,1986,30852,233736],[375775,2057776,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node24,node1032,node109,node1033,node1034,node1035,node1036,node1037,node1038,node1039,node1040,node1041,node695,node1042,node1043,node1044,node1053,node1054,node880,node1055,node1056,node1057,node1066,node1067]
set_option maxHeartbeats 4000000 in
theorem node1069 : search G positives 5 [39375,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1070 : search G positives 5 [48,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1071 : search G positives 5 [2097088,2057776,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1072 : search G positives 5 [860735,2057776,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1073 : search G positives 5 [2095165,2057776,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1074 : search G positives 5 [32710,2057776,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1075 : search G positives 5 [32710,2057776,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1076 : search G positives 5 [235466,2057776,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1077 : search G positives 5 [235466,2057776,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1078 : search G positives 5 [2064052,2057776,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1079 : search G positives 5 [2066299,2057776,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1080 : search G positives 5 [883348,2057776,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1081 : search G positives 5 [883348,2057776,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1082 : search G positives 4 [883348,2057776,63,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1083 : search G positives 4 [2097088,883348,2057776,1986,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1084 : search G positives 4 [2095165,883348,2057776,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1085 : search G positives 4 [235466,883348,2057776,63,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1086 : search G positives 4 [235466,883348,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1087 : search G positives 4 [2094904,883348,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1088 : search G positives 4 [1863415,883348,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1089 : search G positives 5 [883348,2057776,63,1986,233736]=false := by
  apply branches
  have cut : frontier G positives 3 [883348,2057776,63,1986,233736] = [[883348,2057776,63,1986,233736],[1213803,2057776,63,1986,233736],[1213803,2057776,63,1986,233736],[1213803,2057776,63,1986,233736],[39375,883348,63,1986,233736],[39375,883348,63,1986,233736],[39375,883348,63,1986,233736],[2097088,883348,2057776,1986,233736],[2097088,883348,2057776,1986,233736],[2097088,883348,2057776,1986,233736],[2095165,883348,2057776,63,233736],[2095165,883348,2057776,63,233736],[2095165,883348,2057776,63,233736],[235466,883348,2057776,63,233736],[235466,883348,2057776,63,1986],[2094904,883348,2057776,63,1986],[1863415,883348,2057776,63,1986],[1863415,883348,2057776,63,1986],[1863415,883348,2057776,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node1082,node684,node683,node1083,node1084,node1085,node1086,node1087,node1088]
set_option maxHeartbeats 4000000 in
theorem node1090 : search G positives 5 [2094904,2057776,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1091 : search G positives 5 [1863415,2057776,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1092 : search G positives 5 [1028888,2057776,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1093 : search G positives 5 [1028888,2057776,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1094 : search G positives 4 [1028888,2057776,63,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1095 : search G positives 4 [2097088,1028888,2057776,1986,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1096 : search G positives 4 [2095165,1028888,2057776,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1097 : search G positives 4 [32710,1028888,2057776,63,30852]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1098 : search G positives 4 [32710,1028888,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1099 : search G positives 4 [2064052,1028888,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1100 : search G positives 4 [2066299,1028888,2057776,63,1986]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1101 : search G positives 5 [1028888,2057776,63,1986,30852]=false := by
  apply branches
  have cut : frontier G positives 3 [1028888,2057776,63,1986,30852] = [[1028888,2057776,63,1986,30852],[1068263,2057776,63,1986,30852],[1068263,2057776,63,1986,30852],[1068263,2057776,63,1986,30852],[39375,1028888,63,1986,30852],[39375,1028888,63,1986,30852],[39375,1028888,63,1986,30852],[2097088,1028888,2057776,1986,30852],[2097088,1028888,2057776,1986,30852],[2097088,1028888,2057776,1986,30852],[2095165,1028888,2057776,63,30852],[2095165,1028888,2057776,63,30852],[2095165,1028888,2057776,63,30852],[32710,1028888,2057776,63,30852],[32710,1028888,2057776,63,1986],[2064052,1028888,2057776,63,1986],[2066299,1028888,2057776,63,1986],[2066299,1028888,2057776,63,1986],[2066299,1028888,2057776,63,1986]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node1094,node869,node868,node1095,node1096,node1097,node1098,node1099,node1100]
set_option maxHeartbeats 4000000 in
theorem node1102 : search G positives 5 [1236463,2057776,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1103 : search G positives 6 [2057776,63,1986,30852,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 4 [2057776,63,1986,30852,233736,860688] = [[2057776,63,1986,30852,233736,860688],[39375,63,1986,30852,233736,860688],[39375,63,1986,30852,233736,860688],[39375,63,1986,30852,233736,860688],[48,63,1986,30852,233736,860688],[2097088,2057776,1986,30852,233736,860688],[2097088,2057776,1986,30852,233736,860688],[2097088,2057776,1986,30852,233736,860688],[860735,2057776,1986,30852,233736,860688],[2058226,63,1986,30852,233736,860688],[2095165,2057776,63,30852,233736,860688],[2095165,2057776,63,30852,233736,860688],[2095165,2057776,63,30852,233736,860688],[32710,2057776,63,30852,233736,860688],[32710,2057776,63,1986,233736,860688],[235466,2057776,63,30852,233736,860688],[235466,2057776,63,1986,30852,860688],[2064052,2057776,63,1986,233736,860688],[2064052,63,1986,30852,233736,860688],[2066299,2057776,63,1986,233736,860688],[2066299,2057776,63,1986,233736,860688],[2066299,2057776,63,1986,233736,860688],[883348,2057776,63,1986,233736,860688],[883348,2057776,63,1986,30852,233736],[883348,2057776,63,1986,233736],[2094904,2057776,63,1986,30852,860688],[2094904,63,1986,30852,233736,860688],[1863415,2057776,63,1986,30852,860688],[1863415,2057776,63,1986,30852,860688],[1863415,2057776,63,1986,30852,860688],[1028888,2057776,63,1986,30852,860688],[1028888,2057776,63,1986,30852,233736],[1028888,2057776,63,1986,30852],[1236463,2057776,63,1986,30852,233736],[1236463,2057776,63,1986,30852,233736],[1236463,2057776,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node25,node1069,node1070,node1071,node1072,node622,node1073,node1074,node1075,node1076,node1077,node1078,node816,node1079,node1080,node1081,node1089,node1090,node999,node1091,node1092,node1093,node1101,node1102]
set_option maxHeartbeats 4000000 in
theorem node1104 : search G positives 5 [336400,63,1986,30852,233736,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1105 : search G positives 5 [962,63,30852,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1106 : search G positives 5 [1722338,375775,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1107 : search G positives 5 [14468,63,1986,233736,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1108 : search G positives 5 [1735844,375775,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1109 : search G positives 5 [102664,63,1986,30852,860688,1721376]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1110 : search G positives 5 [1824040,375775,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1111 : search G positives 5 [2057776,375775,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1112 : search G positives 6 [375775,63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 4 [375775,63,1986,30852,233736,860688,1721376] = [[336400,63,1986,30852,233736,1721376],[962,63,30852,233736,860688,1721376],[1722338,375775,63,30852,233736,860688],[14468,63,1986,233736,860688,1721376],[1735844,375775,63,1986,233736,860688],[102664,63,1986,30852,860688,1721376],[1824040,375775,63,1986,30852,860688],[2057776,375775,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node1104,node1105,node1106,node1107,node1108,node1109,node1110,node1111]
set_option maxHeartbeats 4000000 in
theorem node1113 : search G positives 5 [1721376,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1114 : search G positives 5 [336400,375775,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1115 : search G positives 5 [900063,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1116 : search G positives 5 [31,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1117 : search G positives 5 [2097088,375775,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1118 : search G positives 5 [860735,375775,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1119 : search G positives 5 [860735,375775,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1120 : search G positives 5 [962,375775,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1121 : search G positives 5 [376799,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1122 : search G positives 5 [2095165,375775,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1123 : search G positives 5 [32710,375775,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1124 : search G positives 5 [32710,375775,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1125 : search G positives 5 [235466,375775,63,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1126 : search G positives 5 [235466,375775,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1127 : search G positives 5 [512,375775,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1128 : search G positives 5 [14468,375775,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1129 : search G positives 5 [392159,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1130 : search G positives 5 [2066299,375775,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1131 : search G positives 5 [883348,375775,63,1986,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1132 : search G positives 5 [883348,375775,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1133 : search G positives 5 [102664,375775,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1134 : search G positives 5 [506847,63,1986,30852,233736,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1135 : search G positives 5 [1863415,375775,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1136 : search G positives 5 [1028888,375775,63,1986,30852,860688]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1137 : search G positives 5 [1028888,375775,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1138 : search G positives 5 [1236463,375775,63,1986,30852,233736]=false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem node1139 : search G positives 6 [375775,63,1986,30852,233736,860688]=false := by
  apply branches
  have cut : frontier G positives 4 [375775,63,1986,30852,233736,860688] = [[375775,63,1986,30852,233736,860688],[1721376,63,1986,30852,233736,860688],[1721376,63,1986,30852,233736,860688],[1721376,63,1986,30852,233736,860688],[336400,375775,63,1986,30852,233736],[900063,63,1986,30852,233736,860688],[31,63,1986,30852,233736,860688],[2097088,375775,1986,30852,233736,860688],[2097088,375775,1986,30852,233736,860688],[2097088,375775,1986,30852,233736,860688],[860735,375775,1986,30852,233736,860688],[860735,375775,63,1986,30852,233736],[962,375775,63,30852,233736,860688],[376799,63,1986,30852,233736,860688],[2095165,375775,63,30852,233736,860688],[2095165,375775,63,30852,233736,860688],[2095165,375775,63,30852,233736,860688],[32710,375775,63,30852,233736,860688],[32710,375775,63,1986,233736,860688],[235466,375775,63,30852,233736,860688],[235466,375775,63,1986,30852,860688],[512,375775,63,1986,30852,233736],[14468,375775,63,1986,233736,860688],[392159,63,1986,30852,233736,860688],[2066299,375775,63,1986,233736,860688],[2066299,375775,63,1986,233736,860688],[2066299,375775,63,1986,233736,860688],[883348,375775,63,1986,233736,860688],[883348,375775,63,1986,30852,233736],[102664,375775,63,1986,30852,860688],[506847,63,1986,30852,233736,860688],[1863415,375775,63,1986,30852,860688],[1863415,375775,63,1986,30852,860688],[1863415,375775,63,1986,30852,860688],[1028888,375775,63,1986,30852,860688],[1028888,375775,63,1986,30852,233736],[1236463,375775,63,1986,30852,233736],[1236463,375775,63,1986,30852,233736],[1236463,375775,63,1986,30852,233736]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node26,node1113,node1114,node1115,node1116,node1117,node1118,node1119,node1120,node1121,node1122,node1123,node1124,node1125,node1126,node1127,node1128,node1129,node1130,node1131,node1132,node1133,node1134,node1135,node1136,node1137,node1138]
set_option maxHeartbeats 4000000 in
theorem node1140 : search G positives 7 [63,1986,30852,233736,860688,1721376]=false := by
  apply branches
  have cut : frontier G positives 5 [63,1986,30852,233736,860688,1721376] = [[63,1986,30852,233736,860688,1721376],[2097088,63,1986,30852,233736,860688,1721376],[2097088,1986,30852,233736,860688,1721376],[2097088,1986,30852,233736,860688,1721376],[2097088,1986,30852,233736,860688,1721376],[2,63,1986,30852,233736,860688,1721376],[2047,63,1986,30852,233736,860688,1721376],[4,63,1986,30852,233736,860688,1721376],[30911,63,1986,30852,233736,860688,1721376],[8,63,1986,30852,233736,860688,1721376],[233791,63,1986,30852,233736,860688,1721376],[16,63,1986,30852,233736,860688,1721376],[860735,63,1986,30852,233736,860688,1721376],[860735,1986,30852,233736,860688,1721376],[860735,63,1986,30852,233736,1721376],[32,63,1986,30852,233736,860688,1721376],[32,63,1986,30852,233736,860688],[1721407,63,1986,30852,233736,860688,1721376],[2095165,63,1986,30852,233736,860688,1721376],[2095165,63,30852,233736,860688,1721376],[2095165,63,30852,233736,860688,1721376],[2095165,63,30852,233736,860688,1721376],[128,63,1986,30852,233736,860688,1721376],[32710,63,1986,30852,233736,860688,1721376],[32710,63,30852,233736,860688,1721376],[32710,63,1986,233736,860688,1721376],[256,63,1986,30852,233736,860688,1721376],[235466,63,1986,30852,233736,860688,1721376],[235466,63,30852,233736,860688,1721376],[235466,63,1986,30852,860688,1721376],[512,63,1986,30852,233736,860688,1721376],[512,63,1986,30852,233736,1721376],[862162,63,1986,30852,233736,860688,1721376],[1024,63,1986,30852,233736,860688,1721376],[1722338,63,1986,30852,233736,860688,1721376],[1722338,63,30852,233736,860688,1721376],[1722338,63,1986,30852,233736,860688],[2066299,63,1986,30852,233736,860688,1721376],[2066299,63,1986,233736,860688,1721376],[2066299,63,1986,233736,860688,1721376],[2066299,63,1986,233736,860688,1721376],[4096,63,1986,30852,233736,860688,1721376],[260492,63,1986,30852,233736,860688,1721376],[8192,63,1986,30852,233736,860688,1721376],[883348,63,1986,30852,233736,860688,1721376],[883348,63,1986,233736,860688,1721376],[883348,63,1986,30852,233736,1721376],[16384,63,1986,30852,233736,860688,1721376],[1735844,63,1986,30852,233736,860688,1721376],[1735844,63,1986,233736,860688,1721376],[1735844,63,1986,30852,233736,860688],[1863415,63,1986,30852,233736,860688,1721376],[1863415,63,1986,30852,860688,1721376],[1863415,63,1986,30852,860688,1721376],[1863415,63,1986,30852,860688,1721376],[65536,63,1986,30852,233736,860688,1721376],[1028888,63,1986,30852,233736,860688,1721376],[1028888,63,1986,30852,860688,1721376],[1028888,63,1986,30852,233736,1721376],[131072,63,1986,30852,233736,860688,1721376],[1824040,63,1986,30852,233736,860688,1721376],[1824040,63,1986,30852,860688,1721376],[1824040,63,1986,30852,233736,860688],[1236463,63,1986,30852,233736,860688,1721376],[1236463,63,1986,30852,233736,1721376],[1236463,63,1986,30852,233736,1721376],[1236463,63,1986,30852,233736,1721376],[524288,63,1986,30852,233736,860688,1721376],[2057776,63,1986,30852,233736,860688,1721376],[2057776,63,1986,30852,233736,1721376],[2057776,63,1986,30852,233736,860688],[375775,63,1986,30852,233736,860688,1721376],[375775,63,1986,30852,233736,860688],[375775,63,1986,30852,233736,860688],[375775,63,1986,30852,233736,860688]] := by decide +kernel
  simp only [cut,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.not_false,Bool.true_and,node27,node28,node54,node60,node67,node68,node74,node75,node81,node82,node83,node106,node148,node149,node229,node230,node231,node258,node259,node265,node302,node341,node342,node348,node384,node423,node424,node505,node506,node507,node514,node565,node624,node625,node652,node660,node661,node662,node663,node693,node725,node726,node727,node774,node818,node819,node846,node847,node848,node878,node909,node910,node911,node958,node1001,node1002,node1029,node1030,node1031,node1068,node1103,node1112,node1139]
theorem reject : ins.sublists.all (fun s => !search G positives 7 s)=true := by
  apply List.all_eq_true.mpr
  intro s hs
  by_cases h:possible G positives 7 s=true
  · have mem : s∈ins.sublists.filter (possible G positives 7) := List.mem_filter.mpr ⟨hs,h⟩
    rw [show ins.sublists.filter (possible G positives 7) = [ins] by decide +kernel] at mem
    have eq : s=ins := by simpa using mem
    subst s
    exact congrArg Bool.not node1140
  · have off : search G positives 7 s=false := by
      apply Bool.eq_false_iff.mpr;intro run;rw [search,Bool.and_eq_true] at run;exact h run.1
    simp [off]
end PEqualNP.Outside.L_meta_60597_aux

theorem PEqualNP.Outside.L_meta_60597 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (33838 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_60597_aux.resultFrom PEqualNP.Outside.L_meta_60597_aux.reject
