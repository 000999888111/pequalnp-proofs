import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78316__k10


lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''


def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 36 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 24 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def rows_I : List ℕ := [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 42, 42, 42, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 21, 37, 41, 22, 26, 38, 15, 23, 27, 39, 43, 21, 22, 37, 38, 15, 21, 23, 29, 37, 39, 45, 53, 15, 22, 23, 30, 38, 39, 46, 54, 15, 21, 22, 23, 31, 37, 38, 39, 47, 55, 26, 41, 15, 27, 29, 41, 43, 45, 57, 15, 26, 27, 30, 43, 46, 58, 15, 26, 27, 31, 41, 43, 47, 59, 15, 29, 30, 45, 46, 15, 21, 29, 31, 37, 41, 45, 47, 61, 15, 22, 26, 30, 31, 38, 46, 47, 62, 21, 22, 26, 21, 23, 27, 29, 53, 57, 22, 23, 26, 27, 30, 54, 58, 21, 22, 23, 26, 27, 31, 55, 59, 21, 22, 23, 29, 30, 53, 54, 26, 27, 29, 30, 57, 58, 21, 26, 27, 29, 31, 41, 57, 59, 61, 21, 22, 26, 29, 30, 31, 61, 62, 37, 38, 41, 37, 39, 41, 43, 45, 53, 57, 38, 39, 43, 46, 54, 58, 37, 38, 39, 41, 43, 47, 55, 59, 37, 38, 39, 45, 46, 53, 54, 41, 43, 45, 46, 57, 58, 26, 38, 41, 43, 46, 47, 58, 59, 62, 37, 38, 41, 45, 46, 47, 61, 62, 53, 54, 57, 58, 21, 37, 41, 53, 55, 57, 59, 61, 22, 26, 38, 54, 55, 58, 59, 62, 23, 27, 39, 43, 53, 54, 55, 57, 58, 59, 63, 21, 22, 37, 38, 53, 54, 55, 61, 62, 26, 41, 57, 58, 59, 61, 62, 29, 30, 45, 46, 53, 54, 57, 58, 61, 62, 63]
def xs_I : List ℕ := [0xaaad9abb7d43fd5b558badfd1bfd69feacb7d457e523ff5fe95ff7764bfebf1c0000007ff00ff000000003fc0fe003fe000ff01f8007fc1fe03f9ff807f87c7, 0xd5566d5dbffd42acbf7556f6fc52b64b575bfbf8dbfe89af7ff26fbbfe4b5fe00000007ffff00000ff8003fff0000000000fffe00ff8001fffc01ffff8007f8, 0xe7f83ff1d6766cfee6467f676d9bfb8c99fd9d9b6ff7dffa4a94a7ffffffebafff80ff80000000ff0001fc000003fc0007f000000fffffe000001fffffff800, 0xf9fff01e2b8b933f3fbf98b8b2e4fcff7e62e2e593bbedfffffffa2292921553ffff0000000000fffffe00000003fffff80000000fffffffffffe0000000000, 0xfe7f7e7fcfefe7f0383860c0c300ffeffffffffffe3d0e3474e8cc3d1d1c6667ffffffffffffff00000000000003fffffffffffff0000000000000000000000, 0xff9fbf9ff3f3fbffffdfffffffffc0f06183030603c1f0c7870f17c1e1e1989bfffffffffffffffffffffffffffc00000000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 2 => 0x1
  | 3 => 0x4
  | 4 => 0x44
  | 5 => 0x6e7
  | 6 => 0x122c
  | 7 => 0x7bf
  | 8 => 0x31
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 2 => 0xa09691b0
  | 3 => 0xac7b9b3293e980796e94c73d1d2b6814
  | 4 => 0xfffa6513fc8f6de5f48dbf95f32926e6f09cff66ece1b157ec46d50de7c76538e5e37f67e55a2556d9301f95cc80ea7acb9d689bc5db6697c1a934ddc1843f02bdafe987bd2c102eb543c228b4df97d0b3a87494b26f9bbdae0b3403ac2c682ea7401f6ba5a75b5ca55045e1a4a2f530a3cf25169fce89fb9b2189e19402416c8d7870ac8d70c3d68517d4a1840833c983a26e6a7a856ec27359de2a6c1429206b852c5761e7b6065d89ed9957d0586f571e4d9947c400b94367d68740c93d8d3d232af03ad4d4af3a8f0abc3766f0773740f147370ce29333a232bd2f4213ce2f2005ef2c77ec952438864f1f5896b91d5b3b20126c373e107e8402107e56dd0d5d7bd00ab3e51707b6558306c5128d
  | 5 => 0xffe0e461ffdbb5a7ff612ca9fee22f23feabe18ffea36372fea2188afe89e3edfe6f68f2fe660571fe4b9f7dfe0a3be5fdfee5d8fdd771dcfdb2d9e1fd7df328fd474f99fd15d5a8fc2c79aafbff64a5fbf0e1c9fbc968e4fbbfcdf2fb79aa68fb5ab42efb4e78c6fb3d79e9fb2f00cefb2eb6effb2a6c41fa9a7728fa90132dfa881e1dfa7e8854fa6fcfd7fa6d700bfa46a95efa1ec9bcfa147decfa05ecb7f9e4a4e8f9c08e37f99181edf987d785f9873275f97db340f96436c7f962a83af92562f1f913db0bf90d8feaf8fbb367f8ef9dc1f8edb1baf8e6570bf8acb292f8702af7f86f943ff843e417f81738c8f80e6f44f806208ff7fbbd12f7e7b599f7e66b48f7c1a22ff7b06780f79e9d2bf78e9c85f78977d6f7777883f774794ff73e6a93f7363ecbf7249e48f7160fbbf6f1b494f6dbae29f6c33db7f6b534aef6a4d40df662cf1cf63045eef62fe614f5ee2a36f5b843c0f5692269f5634acff559dca5f5491676f53fc9f3f514b681f5092ffff4e5085ef4c96b9cf40d036bf408ed27f3f1e936f3d73f4af37e6dc1f34cc048f344c94ff30eb707f300f3f7f2cccee2f2818de0f2692d14f20d2113f1b2e65df18bab22f14cd224f14b0db3f13f2ed8f134c8f9f1336cb8f0f8e18cf0f58d5af0ea9289f0d2fb05f0abe70ff0871ed6f0747314f02c7022f0292e13efcc4ccaef48a653ef44de9feeed4d65eee17a2bee61b8fcee3c5bb6ee283ffdee1f5755edfc5ee7ede618d0ede0d477edc47279ed3e0b55ed25decaed148c18ecfaf592eca80d26ec32b0f4ec02b835ebcdcd37eb8b0961eb5b5e4ceb584b5ceb3c5c88eb2315b2eb127d61ead25220eacba52dea7f474fea3b5a27ea2f8d74ea121ff9e9f888a5e9c1e28de9bca8e2e926959ee9223fd7e90a7f68e8d89780e8d50cfce8cd74d3e8c96f18e8c8c9dce8839ae6e858cdd9e7a218b3e75952abe72cd8cde71d7c8ae6d6f77ae6cf8a48e64bce1de63275e3e62ad5ece5b8b983e5a71da6e57a5ae2e5413e3ce494fbe3e4881339e46b3334e41032ade40c40b7e3b839e2e3a357a2e37b5ccae3481cdfe2f3488de2e21e6de2e07594e2d7cfdae2648275e25e60dde203fb2fe1e87ef9e1ce3f0ae1a9eee5e16c9d67e12d7c32e1004149e0f3fb17e0a012a5e087a5ace028720ee01a0fd8df359f09df194e28def861f0def80bb0dee226d8dedfe078de9f8d7bde7fc653de6bbc07de3b6c69de0b40aedde4bcdaddb8c9c6dd7b9be5dd786eecdd781e75dd0db89cdcf630e9dcd95401dc64b818dc387852dc10e091dbd4bbe7dbaec87edb518989db391dd2da5b6a27da3f67dbda378d47da2f04c2da129c5dd9f2077bd9e6cd64d9c7e928d9bc201dd9bb57f6d9ad778dd99c61d5d95ddec0d9397ab1d92de3a3d9126b0cd904dfe5d8b7d30ed89af198d89948fdd894ca3ad876ff75d86beb85d8224ff3d807d654d7e72b0cd760999cd6d88595d6d756afd6b4ea82d6a4a9c7d68b24c4d660cdd4d635c973d621c3f2d61fbbcdd61d6fa8d5e38b24d5ce768dd5cdbf72d5c8ec13d5713853d54ecc26d54373e2d5219a32d50cdbc8d4d9697ad4b15ba9d4a253cdd492e998d466ee10d409f5a0d401cd0dd3f98e61d3c8e273d3a46f28d365ad98d352b988d32f1d9dd30e8cefd2f1c859d2c1cf63d2be5837d28fa06fd2617aa7d248163ed1dc587bd1caeeb4d14c9433d14561add11e256fd11847a8d106c80ad08e4fa8d07edf5bd076ceb8d023d81dd0157767cff681eecff2b4c7cfddf03ccfbdd3e8cf99758dcf738bb0cf2839dbcf11d507cef39b53cea8edb7ce9de11ace95f4aace6483ebce08e1afcdf1b83acdd80fe1cd7eef75cd6acccbcd424780cd2e986dcd2dcc74ccf64c86ccd0bf2dcc78755bcc710c65cc585d91cc45278bcc1b9037cbe6e718cbdddab1cbd2a3f8cb5e6ed3cb52f3a0cb43ef38ca677cbfca517284ca457106ca20271aca0c3f63c9cbc586c9695d97c9472222c93fa702c8d45a4bc896792ec8759e58c8684766c8238ad9c8155f48c7c8055dc7b81250c7980f55c797d75bc72c1802c709f509c6da1528c6d21655c6b37c65c6ab73f6c699bcbac64f369fc64e89bbc64b3e63c606c37fc5f50c43c5a8f03fc59c7a40c553454ec4e6302ec4c67e52c4bd0e5ec48d8f36c454d65bc445eed5c3fc5838c3a7c2b8c38e1931c381de18c364b639c31d64f4c317d3b0c30f0b48c2c86e16c2b83e96c2a397fbc29195d0c2810904c26d1c2bc2390f74c237ae90c21bbfbcc1c2f705c1b1b554c11a8e8cc0eee0b2c0edf596c0db61d7c0dad6dbc0571c4bc01d36bfbfe66662bfc64d61bfb47030bfb09168bf9691e1bf747146bf53c8debf37f5cbbf2529f3bef99f13bedf793ebe8780babe659b71be5d36fbbe420909be2dcf2bbe169a9cbdf56a0bbdf0d8a0bdecffd4bde86a61bd6592b1bd51f7aebccbb5a9bca9352bbc9ad475bc98f470bc68f83cbc5e3fbdbc3f91bdbc383fd3bc337a2cbc120ccbbc0d4153bc0c5ebdbbdb7e11bbcca578bb902628bb81d926bb28d729bb0b9316bb0af568bad04ea1bacc0498bab5b1f1bab2fe80ba6ab767ba5cbbc6ba04f656b9f67bbab9ddaf4fb996413fb98d897cb98c6ed6b98a672eb989ccccb9816f07b94f7449b9402977b93d4329b8fe41f1b8ca5426b8a4a123b897b2beb8854237b872d0d1b84b4e77b8418ef0b7e2e774b7a39242b6bf2f7fb69de343b6828e15b68261c5b68002c1b592beb0b53bb00eb53220d0b522f020b506bb59b4c8966cb4c6c459b44311f9b4191d29b41911cbb3fe3568b3e6e1b7b3d3410bb3b35fe7b3b0ff3eb3b0ab2bb3799ffbb3772081b3585ae3b33a49f4b29a0057b2673290b2622a50b21c1690b189131db18350a9b16ca03fb16b82c9b169643bb1438a12b13c0df4b0f404a2b0c7efc8b0bb56c9b0b42dc5b09d4ac9b04f542bafb42e98af8c0556af48a069af39e7ecaf236fa5af0773afaede9601ae68ef01ae607067ae5feee0ae5c94d7ae586137ae0d3499ae0a66baae025653adf05364addf557eadd7a0d9ad5f7c76ad212bbdacbb30a9ac95d07fac91d9e2ac8787abac5a91a4ac44962aabc8c99cabbcf945ab9f4180ab9711b9ab4b8635ab0eb8e1aafd1400aaead02baae29409aa9b8383aa94ee15aa5e611baa4a6f10aa3448d7aa1f42faaa123188a9e47ea6a9cd28a6a9c2672ba9930f99a9836079a97628c1a94c634ea90d76dda90c1e59a8b9fbe2a8b204e9a891f20fa89082f6a88cb24fa839694ca838f4cda83181d1a827e7a7a827ab36a81d6a43a7f3d7d2a79e0465a76dde96a76b835ea70ed935a709317ca6e908c7a6d8a9f4a6cf54ffa6811843a672e1a9a66219f3a62a335ea61b3be5a593455ca5709972a53f039ea53bce16a5189808a4a4b072a49b249aa492ee6fa48b3230a47ff90ba47b0ca7a44eb5c5a4498c84a3f90ad4a3d61a28a3d5afbaa3d4aec6a34b573da2be536ba2abd068a24d4c38a22dbd9ca22a7473a1a5b8baa1a280baa196f134a18c16b9a185c3fca1827048a160cd81a159a8faa0e84625a0b0066ba09c190aa03902daa014e9c1a00d51e9a00380bd9fda7a089fa55be89f94822b9f8819869f315bf99f26c3359ee066c69de8e4f69ddc3daf9dcdd3be9daefc459d792bae9d73d9609d0e81159c6765579bf916ad9beb7d609ba2c11a9b9fb17d9b33bea09b24ca629abaa2909a9377b19a8d99149a54563c99fc5f54996fd91d996bb517992a86ff9927102398e97dfd982832c897dd77f29746c535971b6e5d96c122d7966b9a13966162dd965a26e19636bb5696332c129610156e9602de6595c85da795c198ac95a80f2b952d1185952b616e950f4bc2950c89f994c9d66994b059f0949bfe27947934e0945d460c9457dcfa943bbfdb93f33ba493d8f7a193c2ab73936bb95992e8d77f92d175fd92c2295892ac2f8a92a61c10929eb903929472279275c61a92703be2924aa1f79232555c91fe7a0891eb5a3191e420ba91bd8cbc9190a22b9163862b913ca082911c041890ea5e6d90b6011390aabd0b907417709053e2299052565f902d50009011509c8fd5629e8fc894158fa2e4908f9edf548f8c2f098f6ca2038f2ff86b8f2298ee8f1ab3278efa2edd8ec3d2468e7b0c638e0dc9108df88eba8dcc86e18db24fd58d947f2c8d293bf78d2112b28d1c56468cda8c628cc135a78c5d85b18c29a5c38be8b5618b6a141b8b5e9f4b8b50c6be8b3c65388b3264878b3018bf8b0cb5598ae30d258ace7e328a5c5baf8a5a43478a4f91938a3430ff8a32b4ab8a18f3088a091dae89e4fc6b89db0c1889d2d25389a503118991d8fc893c61b6891da5b6891d50068911aac288fff38688f764b88867b98f88639de7881bd404880e7f3487d1343487c151bb87bfc0e787a3386787976d99878e7816878d486c8780b1068768f13587499415872b7850871ee6f487034d6586be39b086b15146865ed6d38633e0c68602d2d985f5b7f085efeff185ee2ae485dee10c85c3dd96857cf88e852f725e85149d7c850e01628502ae5584e3dd7384b5cfb4849d001f8461f8dc845cd5c4843b052f842841f7840c909483d628d083cfbe0f83b6544483a8fc1683a6abb383981699838787aa8376f077836fed4182e10513827b60f08277a1538260a14782428bbc8226db5b822126c1820d8a6c814f0520811b812580c6b4ee80c02f3a80b176bd80a83fd5807b17ae8065acdb80500b598027fa37800fe815800e5988800e126080036ba07fe7bf5f7fda54f47fbe0c2a7fbc4b927fb941387fb5d6fa7f7b61457f7739457f4f36d07f4a3e4d7f3c20f27f1823577f11acf47ec2ea167e9e91b27e959df87e58dfae7dfab2067df65bc57dc215027da3b7947d7381f37d5c24587d18b7537ca54d037c4a1c237c3f51ef7c231d477be2b8e77be25cc47bb678007b7e7ccb7b723ac57b2beea37b2a7fc37ae912517ac42d757abf3b257abddb467aa2d09f7a8b21fa7a8953f97a6ff6037a116b9379d1f09279cf7ef679cb458c79c5da28799c57387990453b7936c8ee792ea731792be42d79158ed87909d7a778b515eb787f25ef7865273078646d9e77fa66e877d1c3ab77ade3797786e889777b59c3776c44c5773ce6c17730eb2b771cab077704ab2e76fcaae176e1927276b811b976a082cc7676436c7617360a7606266975f7855775ccf33875c9ad4775bdb0f3758d2b797579c50a753d1f5b752321117515a64774e2c19b7461eb3573d9bb8473d2d70b73d2bf6973722843735a3b6e732fb38673060a6672ba23e872b25fb07232385371cd5aa371c479ae71b4c75371845b04715d1b8a714708ee712b51d2710c52207106ed907101719170de6e9f70b8f8d9708509df706659d8704f3c51703b7be1700e8141700703546fec5f316f92701e6f5c89006f347a606eed59366ea831d56ea141596e9e9b046e8b11bd6de433ed6dadc30d6da482016d7f21276d6f92366d5d3bde6d5729e46d520b896cfd55476ce6286f6cddff9c6cd1baa76ca754046c37a9906bebed2d6bbefc1b6b9a21c16b8523ef6b3836276adf40bf6aa8eba86a7a95516a4f6f136a30500b6a26380c69f03b8d69eca99069d0ca8e69b58c8a69aa9eed69833d496918302169087dd168ee63e568b6eff4688c8e036874b2626872a344685b0b96684419ce68423910680c5f2a67f37dad67d523e06787d2b267370ff9671cdcf0670fa0c46703f2366700dc4766f6ecb066d50a3e66c7160d667f563e667c8172667518b2664fca1d6608668765e5254965c919106586ffab657da48d653358a164f7094564e9d10064e3b53164a307416490ab3f647da4df6478124e6464205864180fa263d6965063924903635c9c47634625b9633ce8e56309ca3262e429a062cae17862c1d89f62562699623c433c62151f2b620b92b461eefbba61e4cf2061cf427861ce055861c5785d616fa5c46159cabd614ef9e66139a52160d7467c60d2292e60aef0be6080005d607e84ab607cda14606440ac6044376060325357602e5b3a600805ba5fec1e575fd994f15fbfb5f45fbf90355f8aa1b35f6f8a895f6e606b5f6a0ebf5f351d585eb965d35e8904c05e786b495e6a21ab5e6256355e2150725e19ff205e08f7e65dffb9b85df35f7c5d933e4e5d8bdbfc5d8a21655d7c1cfe5d608f6e5d12f6e15cee8dd75cde56875ca0778c5c82c3205c27dbef5c17cd2c5bec2d435bcdfa865bc24fab5bb43c315b66bfdc5b2d19c95aeb7a035ae6a5a15aca04845ab8e5285a860ee75a28ca255a073c1a597e94165972de59595a277358f33dcd58ed1bac58e1cdc85897e3055853b8cd584459295833931a582f469d57e77d7757d1727c57a9a556576a3891574635de5739ee27570eae9a56855d8c5679ea53564c75e3564bba1c564526db5626d1c8560b659355ff21a955ece9d955e4806355dc5d4055a63e74556096de555d94cc554e7fe6553f03c854e1a3df54b393a454ad76f6547a2a54544b3120543e9f1754265cc55408114353d4142e53d1d3f653c1ebfb53465632531c37df52a39c425271f8b252621f805249f1d95244912152354ba3521c906a521500865205162051efa08651a8166f51a155175185961e5148c8545148b46651150bf050fc768050dc174b50aee22a507adfc4505b85ec4fcec9f04f1b1a194f1386444ecca9854eb0fd544e97c2994e7e5f554e4ff9964e03d2294dd0cb154dcf7e424da0e28f4d944b2f4d890c124d1127994d0851ea4cf0cc954cede2d54cab408f4c8c075f4c4a69014c3707984bd7afb94bd1cd644bcf6c534b85cc7c4b7203f94b635e974b5b86d94b4b5df74b3787ae4b2347384af9d7584ad6a91c4abd2f634aaa28cb4a9751ea4a73cb964a6c965f4a6c1d3d4a13859149f24c7c497b1a71497b006a49740ba64972f1c548f9122748a5920c48635584485e39024837a982481f84bf47d83e8b478d30c5474e389d4743ef694702cd9946c515c146af29e346a4a51746a48244467b30db464a6ffe462f6a9945f2384e45acc08f45a7935245955e404566656545194dfd45114cbf450caab74509055444db756844d2985c44a74257449258044474f7d0446b90d3445cbc2c43f56ca543da0c1343c3a56643a05455435194fc431bb43342e786c442aed61242a9fd334290c2a1428d7d2342783da9424ee839423d289141e077ec41ce008941c48cf44162ce6340ea4bdf40e358ed40d40bd7402ecb343fd7e8253f76a9913f01125f3ef9d8313ef755c03ed636003ed0fa233ec8f8af3ea6a9403e981e0c3e6ff3943e2ad44f3daea0c93dac5a7d3d9a3d8c3d95ade73d68ecb33d68baae3d5258ba3d4ea0d43cff69273cd62ccf3c5d91323c5c57b53c2b754a3c2b63953c1251643bfcbf573bb91e003b700e733b6729ba3b36db423b23f9833af772d63ad49e4d3a9fb8093a9f55733a7163403a354b0b39dd3a3939b6e65b39733fe33961b55a394835fd393c2e463901f7b0386cfa3838514ee638094b2f37d8bada37b42a5a37ae4725378cafaa3773a116376b7850374dfb59373e5d1537354f4f372eb294370996ae36fe63bb36bfb35036b7145e36aa917236a6adcb369542da367d0f86366b0b6c3667b9a636656786365954303657c0fc3637b6a4362eef4e36251db535e8006635d7223135cdc5bd35cdac3c35bd46f335b10201357e6f35353848d1352a271f351ab2653514a04f34b779e734b2c1bd34aa95e7347a9d693459824533fb849833fa4ec233f8c03533d73ce933b8377d33ac416c339375663372da1733630b32333d8b303309f2cb32e0bd8d32c0af333247f8ee32462310322a804431acc36e31a5a73031a02860318dbfbb3083dcb630118fea300f71d82fff91242fcc30d62fc6c6cb2fb7cfa72f65ad302f5db6372f489ba62f3e3b562f3561bd2ef3abcf2ee85ed22edb67272ec91b912ec4948d2e5f11292e59f7562e2f106a2e27c3782de215062ddca05b2dce9ee52dbff4f92dae0cf32d96d0492d9401032d5823272d2d7a182d0e71cf2cff450f2cf666ab2ce3f7992cc795372cbae6a02ca0d0122c935b902c6fcc082c59e9212c424b032be3d6e42be3b04a2be0382a2bbef9782bbdbc8d2bbccdf82b9c4a742b94ec0f2b7c3ff82b6556e42b2f37742afa67132aebae962ae35d212ae254fc2ac974002ab12e232a91c73f2a905cab2a1a39a72a04cebf29f91fec29e500b029c23ea829c236cf29ad42ec293f35de290e732028cd198428c57e80289cef20284c2826284272fb27ec86c827d2e91f27b6d1f3279d71b42749dafd271ca8ff26ce59bb26cb3cbd26ca5724264f235826219a5f260a2e5d25d846f925b106d3256b05a7256504202553d6b524f0f4262470303c2462aed1245dcdeb245d00be24554e2123e75bb423c0a80e23c00bad23a4b7672383c0c9237e8367237096b423677517235b938322f0687a22e027bf22deb13e22ca777822c546b322bc16c22251dbdb224b62cb2243509b21e640c621d46f7421a00f73217ab908212ff2c7212f82b1212c37b52100750620f4ac6820f3174320ecbb7220dcc43c20d4f2c420b39c1820886fc72064289f2063fb7a205dd0452051774c203d948b1ffdfca01ff9751a1fe745811fe5b9011fe4133f1f9e1baa1f7caa4c1f4db2ff1f1db4381efb864b1eeb12041ecf9e231eafbf1e1ea110701ea081711e95d1031e7825911e6fe0831e6964d31df2bd9c1d78f6971d2da03c1d2a356d1c8fc81f1c7ebe751c79bde51c00cf091b714b961b093c5e1acccbe41ab9fd911ab96f471a84a8ef1a733d731a731d3a1a5dfa7d1a4e68571a2c39f81a0c73241a072ce219fce19219e3171c19d82ead19d2418b19ce6cc319a08c15199a2e7a199044cf1970ac511960b8ce192d9114192a7e651926df2a191dbee01917a9321913b08518f1ea5018a05f8a189cc67b18802d17187da500186f393c1853f94d1820f60e18183bee17c7b56617bc3989178b7518178b0040172d3941172c9b8616eb1e1a16ce904d16a012ad169507101694325a16781368166e094b1629df6f161fbfa8161426ab16104a5b1601ee7e15e2d83b15df6f2c15d328fa15cf35cd15cd11cb15c56df615be90bd15bcfc231577b8931561fb86153d6c8914f217bf14eec99c149bc889144af4451417883113ee474f13d78fd313d5568c1383c515137a799212eb753e12890e06120a100711fc780c11ea0be911e162d41188025a1162abac1137f123112a3bb01117a63511168a231114a1f01103d656110077ff10bbd0d410b630621093f355107a662210795a6c105821701024f6a50fbd5c100fb124220f9528800f85d28e0ef393d50ec785520ec025c70e5d7aea0e5adf180e5a57460e35f8fd0e09857d0dd400f00db194c30d9285510d7417810d560c840d4522a30d38f9260d109cd70cd175db0cb457110cac1b510c8e7e020c7512870c3563f30c08c83b0bfcf0890bfc36980bd12d080bb4fc910b8b0d6c0b21690b0ae9e0b60abf69850abe2f5b0aa338950a7bdfcf0a6d36800a4355d30a39095c0a1615f9094f44be08fa9be608e167a708a503620843e7bd07ac235d07833fb9072b48d106f4677106c869eb06c5128d06bd30a806409fdd062f32c90616146705b6b69705a995db0568aca705683b5304c5e13b04a46eca0487a96004736437042905aa0424190b042130c40412867c0410039603e3a3b003d2ede203881a8a0383050c0381434d0350fe510342c85d02ed33e402eb033d02e6f3e90225c3cc021ff9d50213d84c0205779601ef269401c1aa8a01bdba4b01777ad201740496016cbc70016ad971012fd512012dfd3c0123060a01160fe300bc1727007598890055b9d0004054d3001641c20015544c
  | 6 => 0xfff971cdffe8c1c4ffe58ed2ffdc8811ffd67a36ffb2c1bcffa73ba4ff99d918ff99220bff8fb7eeff8310f7ff7e7784ff74067fff72f43dff65526bff5f31caff546867ff44114dff4069feff3538bbff2ee851fefbe517fefbe343fef5e234fee0f1b7fed9bd21fed63283fec36bc0feb88aa3feb25604feac314dfea3567dfe949e00fe8ace5bfe848be9fe7f4b0efe6f68f2fe64a21afe55690bfe51510ffe4e884efe4dffa0fe450b28fe41a97cfe394c15fe1f9f24fe1232befe0ab6cefdf5ae8afdde170cfdd615e2fdcebcecfdc712a8fdbf66fdfdb11deafdae3868fda7c343fd9c4b8ffd9c29defd89770efd7847f2fd7658e2fd7318fdfd6c6d48fd578fc5fd48d358fd325e13fd23aff2fd0b105cfd05dda8fce51086fcd07650fcc29134fca75f96fc867aa9fc7be0f8fc7a7c27fc5879d5fc3c06f1fc2127b9fc1b201afc02af1ffbf9159afbf5870cfbc968e4fbc86473fbc2fd3bfbb3c95efb9ca764fb70adfefb570455fb35051afb1bcf94fb1b3ec4fb1ade00fb08e465faf6ded9fade360bfac9cc24fac6c4adfa9a7728fa926e37fa8b28befa886f73fa7e8854fa70dac5fa6fcfd7fa6c246cfa564261fa553c3efa53f137fa47f407fa415451fa363ccbfa3313fbfa2faf8cfa2ea4bafa28c2b3fa147decfa0f125bf9f50494f9de2aeaf9dce626f9d94e4ef9c98a5af9b3d1bef9a3ae58f9a35628f9a23737f995058bf992c7daf991a2acf9876754f9827ab7f97eeb94f97db340f96d661ff96436c7f962a83af954c897f93b5e57f93a196ef9201a91f91d5cecf912c358f90d8feaf8f8ed3df8f66e7af8f301dff8f02405f8c476d7f8c3aa96f8b76933f891f02ff8903294f88ee2d5f885bfc7f881d33ef87de3ccf8694b62f86170b4f860d827f8594a7cf8300c70f82ea2ddf81738c8f7fabb6cf7f81829f7d02308f7c1a22ff7bfdc3ef7a1db8bf7a04883f79c87d6f798f78df796dffff7749822f767369ef75cdceff7460789f73cdb5ff72e266ef7224991f72017c8f71fa16bf718556ef7179c08f6f80a67f6ec0f97f6ce783df6b8a031f6b02d82f699b94df6932397f6919db1f6786459f64aa2f0f63a1266f62abe1cf61d4093f60aec49f6011842f5f37854f5e97c3ef5cdb1ebf5cbaa86f5cb5596f5bef5dbf58e825af57a5d75f578b89cf57307ecf5663bd2f5655c7bf55cd515f5562254f555b294f524b85af4dd16f7f4dc00baf4c4ef06f4bc3b1bf481189ef47c311cf4315f31f3f5903ff3ee64d8f3ed0bbbf3ecc440f3ea8527f3db58b7f3cfb7ddf3ccbbcaf3c754c9f3ae6a0cf39dde7ff39ccdd9f38d8306f3788b1af3714e4ff36f59c2f36d5de3f3697143f3668f94f32a3292f32955bdf30a064cf3073b0bf3064854f2f81d62f2e40e74f2cb9ba9f2cad74af2c6ebdcf2c4c0ccf2b6eaabf2a4dd68f294016ef28c513af288df41f2818de0f27b19a7f2713506f25f689df22a59acf22a2fadf20f9186f20bc163f2087a6ef1f76845f1cb2246f1a9b60df1a9a8faf1829a02f174092bf1638e6af15b83dbf14c0ff6f148ae4af143b143f0e02afcf0dbeddcf0d95b13f0d5dd08f0a75f7ff0a3fdd3f0991c9bf095fb2ef0871ed6f066f921f065c005f06402daf05ec2a3f0528799f038b789f03236e8f02cc605effd0bb2efef88ecefeef11befe4736eefda0f57efbc244fef89751cef787891ef69c014ef6860e5ef5dc480ef5c5e17ef4f5fe3ef4241fcef3a8f5bef1f41bdef0e6e29eee4fbb0eee17a2beee0265beedbd244eed331d2eeccbe99ee8dcf72ee8cdb9cee6ce17bee5422fcee4d7de5ee4cedc4ee485eb8ee44fd0cee3064f1edf95384ede618d0edb9850fed9d3abaed9ab248ed8b0b65ed844097ed7bbbaaed78d83ded6fc4abed6ef052ed510b55ed5050f3ed413112ed30ca93ed2f9f4eed264cdded1c514eed112905ed10b28aecfaf592eccc6b81ecc5c641ecc25b63ecbe744becb580a4ec83dd52ec476ab8ec3a8c16ec371c5eec3493ecec3044ceec26946aec1c829aec03d492ebfe7d41ebf6852eebf173a0ebd23c7bebbc8a02ebb60d8aeb98f4fdeb7bfb53eb6c0defeb6154f9eb5ab201eb1b461ceb0c3934eaf44486eaed8cffeae55fc8eae23283ead46dbaeab98941eaaed5edeaa8e059ea4d5626ea4c6fb6ea327973ea1bd302ea042fe2e9d3b1e0e9d2b360e9c859d2e99b2d75e98be553e98ae1c1e975c271e9579781e93eeccce92fe9dee92739dde90560c2e8ff5d62e8ed01cfe8d58d51e8d2321ae8c0c594e8c065cde8aa0510e89756dee89543bfe893b211e89174a0e88e12f4e88d0f73e870e45de8678bdfe8569e4be84fd393e84aa357e840df68e835a974e8116537e807f490e80002e2e7fcd9fae7fb36c0e7e8e560e7e7d69ce7e2e967e7d7aca2e7d729f9e7d207bae7c39e55e7a52f1be79c2817e793c101e78361c8e76686c6e76522dae7578d81e74d7f4fe74ba4dce72d93b5e70e85cae70cc275e704c11fe7031d9be6f88910e6de7d58e6da70d4e6d6f77ae6d18493e6d13ecbe6c8b542e6be2ea0e6a1d634e68b8b13e67ee35fe6651d71e64b86c9e6487544e639c57fe6163ca8e613f188e60e3675e5f42ad3e5f16f53e5a2d336e59c55e4e59943f8e598c87ee56f2ba1e56a27d3e56580b1e55b5423e5488fbee53f46e5e5397dbee519a30ce5092050e4f93050e4dc2e3fe4d3f436e4cb37a9e4c0e221e4bd5c1de4b9019ce4b1b8e0e498e555e496a5d8e49084b3e4657750e4562638e439cadae432ce35e42e257ce42ac3d0e42769e9e42226c7e4076bb8e406cadde3f2c8cfe3e85352e3e40a3ce3c90284e3c53a9fe3bf838fe3a1829be36180d4e34efa7be3028ed0e2edf4bbe2e3351ae2de59a7e2dc741be2d42b08e2cfd0a1e2cea364e2c53792e2c09bb7e2b93edce2ad5461e29f23a3e272199de26c8fa7e2607a55e25e60dde25e5812e229c8abe2051fbce200d607e1fc1d43e1ee4503e1e8dc1fe1cb360ae1ca4bd2e1bfbe43e1aa3558e1a91218e196767ee1924550e17fd1c0e179d12ee164f904e1539453e142d1d1e139859ee1004149e09bd97ce0934a61e08ca46fe080e739e0703866e05d467be04a8d0ae0457121e03dfd87e033c7dde032c6f2e018c9e0e0173f5be013b2d2dfeb951adfe5e4a3dfdd2ef3dfd4e662dfc2791fdfb483e7dfab8883df9a353cdf8f3d34df8a92cddf872d09df6d4906df6ce286df6c53ccdf5ae744df4cc5e0df3ce9fcdf3ca007df359f09df20b7f4df15e007df05e4b6def861f0dee80646deac4d47deabb170de999411de978314de8f56d0de7b0a83de7a0a70de3a0cedde35f04fde2396d6de012ab3de00d1b5ddfcaf1cddf84d0fddf276f4ddd4b115ddd2e4bcddcfdf17ddc2658cddba2ed6ddb3f0ffddaf50ecdd9c8281dd95b712dd920879dd8af5dfdd86eeb6dd74c0c6dd749c0cdd70546cdd6b7524dd69222edd685efcdd683361dd5b8147dd5ac9ebdd56a98fdd52b1ccdd3ac4e0dd10d1bcdd005ab9dcf45f99dce5779bdcdbcaaddcd95401dcd8803adcc414b4dc468279dc40ae13dc387852dc206e01dc1bb2f3dc053e50dc04dd8cdc0240a0dbfab85fdbdf34eddbc68cb1dbc1a6d7dbbd4184dba90812db9de3e4db908b53db8c41efdb7f2134db7bbf88db784a84db651036db5a3fc2db415752db391dd2db2356d7db1ccd65dafd3f79dadf323cdadd3146dab2dd3bda93cbcbda8e4a93da864129da7e5edcda7cbf8eda6d8b94da66a9b1da5b6313da2ea99bda177c98da16c579da129c5dda112bbada0f736ed9ed128fd9e8c346d9e319f5d9e06e06d9d211b8d9c8db1dd9c29f32d9b242e2d9a46a43d9a06a9fd98bbf17d96c223fd967d269d95ed562d951bd8ed94c60fbd93f0347d92de3a3d92a8d5ad91fdf66d912fca6d908778bd8c771c8d8bd8e4dd8ba63b2d8985843d894ca3ad88a5812d871f995d86d3cead86c857fd8661bf3d8611df0d85f2cd1d852feabd8224ff3d81c0e86d814f0c8d811c451d7ec6391d7dfe1ecd7c7d508d7bf2aefd7b3574cd78dcc47d7872389d783c54bd77c150bd77819a0d7712ed7d769da56d761ebd8d74eca01d74a7b94d71b154fd719634cd7046ef2d7016714d700ab13d6ffa229d6f85203d6f08998d6eeae4cd6e1bd2ad6daaee9d6bbf940d6b9ce25d6b7b177d6af58e4d69ae58fd68b8615d68b4c5bd6687101d63f15dad62c2ed4d609bcd2d603e9f2d5fb8932d5f6e8aed5e5a5bbd5e38398d5e31a21d5e28b06d5dafb8ed5d09d20d5cc063bd5c6f484d5c2246cd59548b5d576d5d0d57197d0d56d25e7d56a3cf7d568d441d555f356d536d3eed525da30d51dd6b0d51d513fd5190519d50dbe78d5002fced4e5a883d4dfc268d4dc0b03d4dbf197d4ce0105d4cabe51d4b90571d4b213c0d4a5a50cd4923067d4915be2d4607b7fd4502ee1d44c6a19d44ab0a9d4402ee0d4331027d4254761d41d3940d4146d5cd40bb6f9d3fd8458d3f92676d3ecf441d3e127a1d3ceb6e1d3c8e273d3bf29b7d3be43b6d398f1ead3918563d38efcf1d37475d5d36abf45d365f546d35d7703d34e44d0d349c84bd3303670d3214f9ad2f4afe5d2e26a25d2dbeb30d2daf229d2d6358dd2c84736d2c4e58ad2c4c07bd282684dd2790a21d2617aa7d25eb37bd25ca490d248163ed23f0a4ed2373ab9d2329781d22ed6bfd224c190d21dc196d1feb762d1f345a0d1f0bd2ed1ef05dfd1d8a673d1d5d9a8d1c70d3ed1c5ed68d1b2f03ed1af9e86d1a63209d1a2040cd1999ac7d177e8ebd15de9bcd14e4347d14d51cbd132688fd11843d8d10e9d02d1081efcd1065338d0f4576dd0e8c1e0d0d871d3d0d0155ad0b682a3d0b186e9d0aeab3ad0a3b8d7d082aa32d04ae377d0235e08cff24013cfd839f2cfbea8a6cfb8b42bcfb1ea29cf99758dcf97731acf92590acf90784fcf8e79a3cf85b301cf83a405cf68bd61cf5cc26dcf58b0a5cf5197bacf3f412bcf365a2ecf1f63a1cf0dc198cf0d7246cefd6509cee35310ceb84b54ce95f4aace87fcbace83ebe8ce6ab773ce6483ebce59a278ce56df91ce3f580cce19835dce161f6dce13da76ce1214d3ce06a7becdfc3f39cdcc2886cdc3d77fcdaff6cccda4b662cd9ed3aacd955751cd8dc614cd6acccbcd570cebcd4fa11acd4362fdcd402661cd2236b8cd153ee0cd152c3dccfd1cc4ccfcb1d1cce9bcf7ccdee8d4ccdbc23cccc2b1c0ccbc365bcc9f0fc6cc839e2ccc7a14e1cc710c65cc6eb97bcc64bfedcc5f9dc5cc5dff76cc4e57c3cc4e37c5cc2b5608cc251799cc14b0dfcbf71fcfcbedaca0cbe35fb8cbd5f4a7cba4d35ecb93a57ecb6bb7a6cb581bd7cb541682cb4e9b05cb4e65cacb43ef38cb41d85ccb3dca69cb31aa55cb2fc461cb2c8081cb26437ecb21699acb1b9d4fcb1b147dcb0e7bc6cb0689e9cafd283acafd22ddcafaea25cadd7faccadd3bf0ca9e423aca901ea3ca88fb53ca757047ca3f3c5eca3b75f2ca18f781ca0ddad0ca0c3f63c9fa9e50c9d7946ec9d4c600c9bb6de4c9aadf0bc9965089c99245f9c96127bbc95f47eac95ddd48c9472222c9434524c94297b9c9370355c92c408cc9288541c91bdccac8f11a79c8ee7801c8edb8cdc8ece3f9c8e2b529c8b79f6fc8aec458c8a501d6c89c0abec89c0205c896792ec891dd53c8910aa7c87be391c86631d4c8500122c8463847c8429e92c813c2ebc80ac9b5c8051e93c7fc3b71c7fb43bbc7ed68f0c7ebbc77c7d41549c7c8055dc7c153c2c7a893d5c7a50561c795b2d4c794042bc779e390c77585abc76e1bd7c751f28bc73dcec4c72c1802c6fc3389c6f9a7c3c6e53d17c6e51d82c6d71ae8c6cc8fc8c6b3afa7c69e4e66c67242c6c6500079c64b3e63c63ae4dec6379ff0c62b0025c61c5bc7c5fc5563c5e3f795c5cfdc14c5be00b6c5b967adc5b56a28c5ad19d4c576b5b6c54f76dcc54c71c3c54b1a19c5421b9bc5064da0c502233bc4fe404fc4e25169c4dbbeddc4d6db3fc4cb0492c4c67e52c4c64441c4c2ebc7c4a09cd2c49ac0b7c49a1749c473a261c469d15bc4528124c44f86a1c4385adec4311786c42c51a8c424c78dc41fe982c411e8e0c3f85929c3ead987c3e93318c3e401fec3e3b8a9c3df3364c3db9271c3d55f91c3bd5b00c3baecc4c39f337dc3972e90c35ca9a5c34f4db0c341197fc33dff80c33a31a4c3391793c3167158c2e98606c2ca92dac2c3b029c2b98131c2b01288c29f96bdc295ff67c28a699ac283c19cc263c73bc2597a60c24ef890c24dfc3ec24deadcc24828c2c2390f74c238bdfbc234e038c222601dc216b875c200f033c1eca099c1dd3defc1d65cf3c1ce5303c1c05935c1bf16c4c1be69e2c1a9c83ec18ea064c16b3717c16a864ac152237ac14b6197c141ee74c132f733c111f070c0e6fc4ac0e3cbf7c0df7990c0d923fac0c72e7fc0baf74ac0ac7814c0a3b31ec09e8373c091bb64c08abdbec0755ec2c060f481c0571c4bc055ca99c04d9552c0385b05c01e1b07c01bc696bfdd2efcbfc4e0b7bfbd7015bfb2cc0dbfb09168bfa12744bf9fb874bf9e7476bf8cc5ecbf8731a5bf6015fdbf58eecbbf540057bf303b63bf2f4577bf16822ebf0d9662beffeb93bef0f57fbeefaa4abee97bd8bee4e633bed57a9dbec66dd7bebeb0a1beb79fc6beb041c1be94fac5be8780babe78a2aebe761a3cbe659b71be4a615fbe461504be41125fbe33854fbe299a9dbe192459be169a9cbe093a3ebddc66e9bdcd03f9bdbb0f68bd93ccc9bd938a90bd8eea48bd8ed4d8bd8bc632bd6e7a71bd65feb1bd511d39bd4cc89abd3d192abd35878cbd2c9385bd2b827bbd15f40abd0efc6ebd0ecdc2bcf2731bbce0005abcdd99b3bcd030acbccbb5a9bcc2ba8dbcb05344bcaf1f9fbca45579bc994ac7bc84bcbabc767172bc559ac6bc258b79bc22ad1bbc21fc41bbfc0e43bbf49a50bbe9c2d4bbd879a1bbc94762bbbd4743bbbbbbb5bbb3c4b3bbad1adfbba953febba1192fbb9f7e9bbb9cd084bb8fe87ebb7eba78bb64097abb5f55b8bb4e3e60bb2fd411bb2ee885bb0af568bafa21e2bae8597fbae4ef79bad04ea1bac21b5dbab2fe80baac7102baa72152ba82772bba6d4fbdba371ca1ba13d468ba116e51b9e8bcbfb9ddaf4fb9d195c7b9c489aeb9b2a331b9a92be5b99bd30cb996413fb9959989b9850bbfb96f1a05b96df2c7b94ab38ab9402977b929cedab929bbf6b9289f19b9250d2db91973ebb8f3e8bdb8e68e4fb8e35c84b8d3534ab8ceffd3b8afe2b1b8adc11bb8712315b86f611eb86e01c5b843fd5ab8221ca8b818724eb81497a4b7fe9debb7f88778b7d633ecb7d0145db79d001db7949383b770d45fb7618d6ab74576dcb73ec79fb6ff5df7b6fdc8d7b6faa039b6f12938b6f07ddab6e3b3bab6c30a2eb6bda0cdb6b8ee9ab669f601b64fd5c9b63d0dd1b62f7563b62e1b51b60fbf04b60d4b10b60304a5b601124bb5fd2a24b5e416fab5e3aaffb5d7ac25b5cfa80fb5c410e9b59efe41b59a83f7b598b3d0b5974e5fb594c53eb5916e68b58a6908b581014cb57afc32b578e9f9b55f3c62b558dd9cb5570c72b551d7b5b546f595b545dcc1b5317695b52355e9b50f9228b4fc7b7db4ecbdf1b4d8b518b4a587c0b4a2d349b4582270b44cce9cb4398d54b434a762b42a626fb4191d29b3ee5753b3eb1eefb3e4a220b3deaf71b3d3410bb3c78303b3c6cbc5b3c0508fb3bcc4dab3b4c664b3b246c2b3b0d37fb3aff025b3aee516b3a871e0b396cff5b3744458b35f8baeb35048beb339ab25b3364979b327adf4b3162605b30e3a8cb30cccc4b3042613b2ef08ebb2ec79d1b2d087eab2cfed63b2cb03d7b2c2e60db2b0e882b2a8429cb2964565b29408f5b28dbd2ab281a784b2622a50b2553922b2129617b20c5411b20c0a39b209a935b1fc58f2b1e47e6bb1dc4c94b1dbd55eb1d3601bb1bd84a7b1b77fbab16d580ab16ca03fb16785d2b14df91bb116adfab1159ad5b1112cc2b10f4e3cb105c675b0ff7586b0fcdd18b0f41d7cb0dc2434b0c98eb6b0c7efc8b0c0c106b0b72e81b0b6a80bb075b144b0757f3fb06d037fb040841db011d48bb0119002b00da787b00989c7affa056eaff64b89afe7dabfafe70528afe467c5afde5c6dafd0cec8afcb6a96afca8a1aafc85308afa5eef9af9ceb26af9c1f69af9b9676af9810c2af8c0556af84558caf7c84d5af7b604daf7b4435af7345b4af544ef6af518983af4737b2af4254b1af279cffaf1f7b75aef4c517aeec8973aecb6819aec6c4bcaec2c29aaec02116aebda688aeb9e24baeb71a88aea8a31cae9a256eae971520ae8dbb18ae7e948dae68ef01ae66cd25ae586137ae44c2a1ae43c6f0ae4295f8ae410c77ae3a393dae2cb3e4ae21c160ae0c7614adff2bc9adf67ebaadf4881badbee78badb30df8ad9af6eaad86902cad71e596ad71ce01ad695241ad0f1725ad05b604acf4ff85ace73ca1ace393aface353eaacd91942acd6d312accd2c89acb953ceaca8734aaca657b8aca5bcacac96d879ac967b88ac91d9e2ac786dd4ac5baef1ac59306bac56fe5dac515518ac44e15bac42386cac31ae9cac2abd7eac12f380ac07f653ac07eb47ac05f98cac041094abfe49cbabf84c1aabdaa651abc86798aba82788ab73def3ab6a4341ab598be1ab4a6ac1ab459644ab430dd2ab0c338fab02d8b7aafb675daaeec781aae9379faae54605aae4bfddaae3287baae06c3caadb8bdcaad9036aaad4524daac970a2aaa74893aa885b5faa84f9b3aa826f70aa823549aa80f5b3aa33236aaa254bb5aa24c02baa20f6eeaa110f4daa083ccfa9f442aba9a19efba9a130b8a999fd88a994bde4a990315fa9806f28a978dd38a97628c1a972fefba969b469a9563b89a946439ba94631b4a9445c5aa9432d1ca93f0204a938ce2aa92ef749a90e4758a90b2c0ba9041783a8e93a67a8de46b8a8dbbe46a8cd9617a8bfb13aa8b204e9a89949dfa88c6456a88585b9a87383eea866968da855a6d2a854db9ba8501e21a83910e4a82d8fc3a82c736da81d6a43a80f05b2a80184a6a7f89855a7f61adba7e471c3a7c5bf64a7bc5e3ca7bae3e9a7b26829a7831c0ba77b9814a76aa4dfa75f7461a7566c28a756694fa740602fa733f071a72c69d2a724bc0ca71f7b39a6f80784a6cc5c05a6c52483a6c0d8d9a6b812d1a68d7c43a6831e16a67f6be7a677f1d0a666907ca64bcd3aa63c0d9ba6329a27a61ae61ea61a5549a610dbc8a5d20333a5c1e005a5b0501aa5af592ba5a9190da57d00e0a57c419ba57a389ea5514764a54645b2a5189808a5083350a4dbc3cfa4d54066a4c9beaba498d7b0a4701af6a46cb94aa464685ba45e7b96a44eb5c5a43f57b0a43ed3efa43e18daa4217708a40fdaa3a40d9835a4060a16a3f90ad4a3f319f7a3e52bc2a3dffe7ba3d4be0fa3cc0ec0a3c25b28a3bd0335a3a214f4a3a1ac9fa39420a7a3922de1a37ffef3a37c808ea370d093a36d8a30a362df3ea35794c5a3572813a34f1905a34e8271a349008ea33a7b49a3296d17a328ce12a31c6199a314e92fa3015489a2fa320fa2f2db3ba2e6eaf1a2e3c3caa2cb839ea2c91aaea2c7dd93a2a9d4cca29e0c37a29aed5aa261d481a257a13ca23223b2a21657a7a20ed54ca1e4941aa1bf8beca1be4608a1ba25fba1985964a1820d09a17da56ea1615b34a15e1226a151a6cba13ec396a13d3abea1368588a1326f35a131ee5ca1050ef6a0f75605a0f56a8da0e91839a0e79854a0cbaa26a0c0b2a6a0a9d24ea093a282a08d4b9da07e681ba076c578a06e724da0635ef9a05eaef8a0598437a043ab25a0400d19a03b9774a0208e7ea016abbea00feaa1a00578be9ff0efc99fc4d5eb9fc47fa69fbeb5fc9fbb073b9fafbc8f9f993d489f9740289f94822b9f7613d29f5e998e9f5997609f222cb89f1ee3ec9f148d0f9f0ed3859f04f00c9f03a4609ef4be469ef4ac1f9ed347ff9ed173f49ec704de9ebcfffd9eb822509e9d612b9e9d48909e9006799e604dcc9e56f7369e54e8df9e3d2b859e16b80a9e1582079e1493ca9e12d64a9e0811759e02b6399e018ca29dd3d8479dcceb599dc45f069dabf5269dab86289d6936bc9d5f22819d5bf7739d38497e9d308c219d2aa4699d20a06c9d00e0949cfe3e989cf97e129cf1527f9cea37449ce185b69cd3c2609cc782a59cbbb0609cbb3e9b9cbadd2c9cb5b4a09c9d46699c9b39949c93ec159c6d42d39c5b26c39c58d3dc9c54cd9b9c3dd5729c3b012a9c3848849c261f439c17cf6a9bf063d49bd92d6f9bd3ed549bd2590b9bc45d809bbc37489bbbdcf69bb8e69c9bb8536e9babd89a9b9fb17d9b8b79e19b7c9e369b5e46c79b59bd6e9b4297ec9b242fe89b1dcfc29b1cab949b1b49f59b10ba869b09c1f69b0076699ae84a129ae674759ae388889ae121d19ad4dfb49ad2bc4b9ac9432c9aa8907d9aa6b01e9a9c2a0d9a7e6d809a7dd4f29a7711079a7683909a7346869a5d77c59a5a20ae9a4d7b0c9a46df1d9a1c19ab9a1a16669a1341f19a0fe5729a08d1be99d542f499c8f1ef99bf973899b88de9999beeca9996009e99759f03996bb517996324d0996114a9995617fc99497e369948a60299351e889933cf74992e8a169917e096990fba5e99059a779903551e98fd4a3e98fbf60e98fba13f98eed04b98b896a198a96afa9880bae0987b95379873301f98724e019871fe8e985b7f679854778e9853814798362962983334f8982cbd58980648d79800a06997fde59d97fdc5ca97e80b4f97e6a8d497d3a3ff97ba83e997a46595977a5a99977533ac97741cb39770090697642abc975f279997507ea2974243c4973437d1970ded20970da5a8970bec169703ff1f96da38ac96c9822696c64dfb96bc290d96b17dcc96ad1e2b96a0c359969226a996899dd796844c5b96808a78967e216b967d074796643621965cb66f965a7f4896566346964d606c964b7d1f96485ea896369568962b617f96142f5895f6c1db95f0da6a95e8995195e21e0795d88fd295c85da795c4dadd95afff1795a7889195a4040195a2658a959055bc9582ed78954c6579954221fc95392186952d1185951908e3950f4bc294fff4e794fcd1f994fc81e094eaa5b194d49e2d94c9865f94aded3e9475c8ec9462fcf69449694a9442853c943e554a9431b0179430cebd942ba17b9417a66e9415dd659412f409940322e69400c0bd93f4625893f13ab093e7414b93da35cd93d8f7a193cb2b4193c0f36f93b9c86293b8f77f93b87c9f93a9d6fd93a32be993a1e60c93920f5f93903d099389b0ab9378f031936fbba4935e6fe3935183ec93451230933aea199336959c9335b97c9335af7a9325bfb492fba79692f845ea92ee925a92e8d77f92d9748792bc1c5892ac2f8a92a86da892a24529929cc8a09296ab66927662d7926a79fd926280fa925a27d092579b60923737d6922bd12892228cd8921a83bf920ce0149206832591f1b67f91e93abf91e485d791d6e2d891caabd691bd8cbc91b6f76691a8d0e89192ec6491697fe191633c689160be7b9110b9599107e8b390f3cbf690cc8d9590c7f03390c66bbc90b3f8219099a1ba909619729078770590783377906e1c03906af334905d454090551f0890540d549052af9e9021fad58fefe5708fef92608fd614348fc9c1bd8fc683f38fc495c98fb4b5d38f8c4ae48f882f608f7594e78f36e9128f2863d98effbf608ef751918edd85108ec806348ec7bd738eb06f7e8ea4687a8e9ef25f8e8ee4c58e76f3138e698f8e8e5c4d508e5a52738e52cca08e4d1c308e3b8dd08e3279958e2b05bc8e1fa37b8e0dc9108e079d898e077b378e0068ec8de73f688de35eb18dc0fb548dacadd78d9f559f8d9196948d9028a38d7922428d62cac08d488c9d8d3f454d8d3678eb8d2902278d16a8108d0a1bb38d068c578cff86428cfcfdd08cfcc7ae8cecae448ce337318cd9e34d8c902d3f8c8f7fd08c7cd45f8c6b84728c5ad3378c5877f98c56e42a8c4d9f748c45a7e28c42376f8c40a22d8c23159f8c230ec88c1836998c002bc28bf9f61c8bf9b15a8becd9c28bc480fe8bc3b6308bb6c5118ba693338ba44b2b8b9cd79e8b9458bb8b90907f8b8f00078b82155e8b8107a68b733c148b5711868b524e548b50c6be8b3e29748b3074738b1ab0808b099c118b088ad08b03c9f98afc7df98af7b4538aead08f8ade9df68ade42378ad24f7f8ad228fb8ace7e328aa13c018a9526ef8a6cdf5f8a6c65f78a61defe8a61d6b48a166a648a1416e889f030d889ec2ff889e83a2d89e4fc6b89c3d4ae89aca19489a50311899fa265896cdc688963b84a895e3e3689560bd98948e31b8940c06d8927430a89234fb08911aac288fff38688e412c488dd25d488d80e7388b422f788ade21188ab7c518878581d8863276d885b801e882c381f88240aad881bd404881a89c28810ec26880904f28806dede87f5fd9987ea8bd087e2c7bc87de087b87cf25ef87cce35487c2066587c151bb87bf37f487978086878c0fab87790efa876a40188760cee387537f038739ceb086fdcafc86fb271186f9886486d77f6286ca30bb86c2531986aacdca869ee54d869b00ac866ec331865ed6d3865e43fd865be809864d01f886466a6e86394dc3861e04ad86162380860879e685fff63085f8910085e8e87b85debd5485d021a485b9605585af51e485ae6cba85a7e2318587f18d8583a15d856829298567b5d385597855854ff370854cdfe18530cc78852330cd8511784584fc4aa984f9310b84f6c14a84f36aac84f342ee84f0bc7684e6c77784e59f7084e4fd6384d5f8fb84ceb2cb84c9fe0784c8448b84c43dd384bd6d818486b20e84788b7e8477fcc084655c25845fab69845a27bc845222718451626a84396878841112218405259184050b4183ddd0c483d54cb883cc90c383c692008388a90b8370234a835624e283554042835221b2834c44a8834af1d48346add2833fa3c6832524c383101506830b63cc82fa4e6182f33f3982f0930f82bba0aa82b1460382a1385a826e7b258265c26d82651f93824693e982372df2822d25de8229610f81ec79a781dad3298176daec817478d9814dab99812af2eb811b79d9811b1ba380e990bd80dc1cb680ca1b2c80c02f3a80bd8dd58099bc1b80895b6b808451a7807e92ae80541e008039e8ce80341573802c0367802b1b69802b0ba58025a3cc8021207e8014c3dd800e5a7d800b78af7ffc5c457ff94dc57ff0c0a87feca7f17fdc4cb87fd2a4f57fca019e7fb9250b7fb270087f980b547f832a527f65399c7f31471b7f2910267f24bb537f1f4e127f065a697eff81937ee97e187ee7de087ed2fdd37ea66cba7e9ef34e7e8b5ebe7e86e5f67e79eab07e4336e17e3460067e244f767e244b527e17ef397e0b9aff7de5ff907ddaf37d7dcc6e9e7dac257e7da25d687da03c0d7d93426d7d7f12057d6cdf777d6112407d401bf67d3468a77d2564f07d212a897d15e3207d0ff3977d0e63977ceec4607cd851dc7cd618db7ccaaa847cc389817cbb71637cb59c867cb23ada7ca54d037c9df8a97c99b1d67c86233c7c751f3b7c4729f27c3f51ef7c3cb3ba7c3b0dcb7c35a1be7c1d23347c0783557bf03cb67be5b1087bd429937bd3962e7bb3c00a7baa9fa27ba234b07ba012a47b9d9f797b9683667b963c087b949ea77b9304607b7f2aa67b7e7ccb7b7e591b7b7902ca7b723ac57b6024657b4f7e2a7b4c1c7e7b3e73b37b3939967b2beea37b1fb1ec7b1de7c97b1bb9df7b06ee5a7b0601757afff4b07afb2b5d7ad51e5a7ac4e55c7ab9b6d87ab111b97a9980cc7a9417d67a90fc447a90c12c7a8bf19e7a8853747a5b92fd7a2ef1287a2c55b47a207db77a1c1d1f7a152e6e7a1188ba79e22a5579d846ac79c4a25b79bf972a7990453b798aa390796594c3795f73037945d0ec793802887935dcd779294a0b792126a0791eb0c578f6a54578eea70078ecf92678d12c8978cdf82078c6457678ae1339787d1218787975d3787829407874b6ba786f0f797865f80378610311784dd888784c7de2783a8c7578210c7e77ffb0cf77f7a53477ee706077edfeab77e1a67f77d1832377c322da77b32f4e77ad6525777f09977771962c776fd0b8775dc4e6771155697703e4bd7702818d76f1175176ea296876dd895176bcd4a3767fe19e767e5b1b767890ed766ced047664b5667617360a76126ce975e7809175e39b4475db1dc175d5963075d3225275b8e8b1759f9f7e759c63317593709d75904ff47587d23b757bc39875786fe77577945e754a38ad754488fb752beb187520150a751fb67d751f2f3b750e657f74f4fcf274dd519c74d19d1074b72c8574ac4e8d7478e9e8746eb1fe746d056e744717497424e9a5741813dc74104c71740526a173f5a5bd73f38b4073e5559e73e2ab6c73de9b5c73dd1f6073d4330373d2d70b73cfa99573bf5ec673bf2bbe73b62c6c7386d96873667bc2735a3b6e7351bb61734d4d95731d3e8f731665087314db787311205b72f3acd972e0d38572dcd04b72dbb60b72d33a4b72cca72a72c2652672a8d78672a8d02272a736c27299df2b72946755728fda0d726c185f72631a6e725936e8724d3bf47243ed8b7221fb2c7218ba2171dbbb4971db739271d4a05771cd030b71c479ae71c2c86671aa3df37157904f714698fd712a82dd711a7f6a7110ff73711070c07101441170f8942770bceb1970b8db5c70a86641709a5a0170966f2f70957e3c708509df706659d870654f6770651bf1705aefae704d1085703ba9607015ee697014bb7e6ff2c2346feae39d6fe4f5ba6fc308f46fbd55c76fbb68956fb9b3d26fb6b1a36faf98d66fa8593a6f993f686f8a17e06f83b2776f6bef906f60ae616f58256e6f327d286f2d4aca6f2ca9616f2a20ef6f28fc266f23b2ef6f119eb06f050a166eff6ec86ef654a56eecb5d66ed823cb6ecdb9d16ec42a936ea141596e97e5686e8c4a3d6e7966066e6c9d0c6e681a206e67b1c36e57b66a6e56f20a6e554a396e5335876e528ccd6e48055f6e3f4ce06e3c381a6e0536cf6dfcb7f36dd4845e6dd185736dc9fabd6db6510e6da4e5b36da482016da29d476da18fcd6d9b6a136d95efa76d85ade86d5d63246d4b0aef6d4569aa6d42551b6d3fa4506d2fa76e6d27888e6d2286a86d1c333c6d0efff06d0d124b6cfb01386cc480546cb70bd16cad61016cac96296cabaacd6ca6c4576c9d9b9e6c8f05196c8299e86c7da4746c7b34b26c7782c56c66f70c6c588f926c4f3bbf6c405cfe6c300aae6c2cab546c1fb75d6c1b82fe6c18114b6bfe50cf6bfdaa136bf630ff6becd5e36be904986be52f0c6bd920e56bbb16876bb7c4d46bb4d19e6ba569c86ba4ab206ba1dd1d6b9ebe516b982ca76b7b24a46b58f99c6b5784766b56ef746b4ac7366b47cff96b4257266b04b1b26ad84cbe6aafa9216aadd43a6aa8eba86a7c9b1d6a58f6f76a4ae9d66a2cfd626a27747e6a2368f76a233b776a2320b86a1f6e526a1881fe6a0ac0956a08cdb46a02050769f5910f69dba68b69b9488069b1caa869aeefe669a94ee869a2274b69976337698eb9306984807769679a146966bba96964b8b3694d82126946a9a8693a7e96692e991069235091691fb2ea6908b37668f9f8d568e535ef68ccc74868ccb3d368ca6e8468c210c868b57968688240b46878fd2b686064a068542bab68416cdf683fa1696834ebfe682722e7680b010f67da43ce67b4d4e167ad7eab6768c8cd6768c382671bcb19670a766866e7e9aa66c48a5e669d20656697c3c2669195f1667fd763665ac0426645a66f663cbd2e663530d166321a8066278b8965f4da2565f346f965e5254965db821c65d75f5565d7182465ca83bf65ca160965ac85ba659b384b6597935a658f5023658f1a0b6586ffab657ae321656f734265539497652ad9a2652a504c65175964650f9070650f7715650a630864fe21ae64faa51264eaa46364e3b53164de692264dcf65264d5aecf64cb042664c7487c64bf4ecd64a3b8e7649eaa00649af394649954446490ab3f6481dcbd6471f13d6470f9c8646197e664523347644fc86664379eb664337f52642f0044642a466564244ff664135edb6405bc0b63faea4f63f124ff63ed326063ea17da63d6120f63d4afcc63c4ee4a63ae194763a0bb7f6399b59b63998a3f63910e7f6386c82a636f9073636a19096367bd7d635c654f634625b96344835a63430ebd633ecd7b632908b9631eb0d4631b5ad76317a685630b102863093fd562f12d4462dfcf5462d828e062c3d61062b08eda62a9e72f62a6858362891fb76280a1b86275eaa06271143f626ff3b362562699624684726233ae2f623125bd6223fbd261db85fb61cecb5c61caf56361c7491261c5b07d61c0938261bbec6561b9f16a61ad1f0d618efdb8618c7546615ebc61615689d961491c52613c8877612bfb59610ba76c610845c060fa64f760f9ef6660f01f1a60ec4d4860b3f78d60a89aec608c1f54607485d760679b36605b7eff60493f4e602c4f14602b33b1602214ec5ffe48c25ff6251f5fe31cef5fd8e4d15fbfb5f45fbd931c5faee3c15fa2dbe55f79bb425f5fb4de5f351d585f2ffcf15f2e34945f2d747f5f1ce6b55f1c621a5efffc5e5efbbfbd5ef8c4e35ef7cda35ef53bdd5ef0b4835edfbf995ede83965eba68665e828a355e7c91865e6e50de5e5f2e6e5e59b3e45e57f6135e5260195e48e2675e43eeb95e314bd25e24cfc85e19ff205e14a9395e146cfb5e0f99765e0f647c5e09d3525e08f7e65df426705ded7ba25dd47e865dcd4e4d5db8da3f5dad25445da8fa1c5d955f155d93f2165d7f51995d6362c55d608f6e5d40b9ae5d3aec555d2feeee5d2a25865d14d9f15d12f6e15d0151035cf9585d5cf6cc365cdf59645cde56875cd9e27e5cd5bb045cd42dc55cbc49b35cb142125ca0778c5c9e68055c8f00805c85750f5c739a5d5c45e6e45c2db6485c1cf3f05c1bd5e15c15ee3b5c1066855c06b7925c00f93c5bf9b78e5bdf55fb5bd2e7295bc6eb245bb29d665ba2a8625b999cc35b947e035b7e17625b75f12a5b700e415b588c735b47d2095b08ebd55b057bc55afc13395af3294e5ae6bede5ae03f8d5ad6ca7e5ac870555abdcd1c5ab272b55ab0f9eb5a8ad40d5a7c728f5a738da75a6b6a8b5a6877cf5a5e2ee15a4194cd5a4184095a2674485a1a84c15a1823b35a0fc7a85a0ad3ca5a048d2c59cab8c459c3838e59b4ebf559a11b55599ab6c75995169d59905484598a9b7c597912d959768a6759664cc35956056259429486593880f35934e9c65932be0f591fc714591c86575914d0de58ec541a58d7bc9f58d04e8a58c0d5b558b1c8ae58aef59758aa07fd589d6e59588d2d9e587b7b7558719eb6585f57d55849a15f583cdd28582d3be7581957c3581664355807944e57f3a7fc57e56df057e14e8257913ddb5778839c576711cb5764a5b8575af5b4574f447a574106085740bd7957337b6f57325fe5572ef68357135d9756f2c7f656e1455556c51d4d56bb63c756a36b93567bf73a567656d3566a65ab5667dbdb5661c6c456562ff7564e9635564c33275630bb51561dd069561044a3560a4f2a55b4b89155a3cbdf55a22260558f045e55855a35557febf2556b942c55573709554f95585548e845554777215524f9f655199e605515c3b555133b4354e7ecbe54e4c23954e1bcb254d1330f54a6f998549f7ab8547af4b754732444546f8a30544978f65447d5055425bcaf541e064453e3ccaf53d4142e53bc998d53b6664253b3151153abed8b538c4635537b76655364540a536370605361b8665353a8e953466bb05327b4d253268034531c37df530c936552c21a3c52bc90c252b7b58e528fdeab528df6f8527099f1526580ed526540bb525683d252542bff524fe0cd52462caf52449121522516df521c9b1f521218d95205162051fed27151e7e84051dfb2e651def2d551acdf1b51a6bddc51969cc85161c4e9515a21fa5156681c5148b4665144c8c0512f8de3512b6a445119606b510495f950d3f8c150bc780450b25a1d50b0db2250b044a350a826a85075c243506db2035068ed16505f1b3f5045f885503df747503229b4501e37885011c2ac500c3b0c5000edb54ffeb5964ff516664febb8ff4fe9514f4fe1c25d4fc4ef334fc25b7e4fae65c74fa4a6794f922aa44f8a391f4f807d8b4f2ad29a4f040da14efb21334ee830ea4ebef8aa4ebd6b314eac16d34e9f51f64e9acb2c4e986a7c4e97c2994e972dfb4e8671ef4e7c16dc4e256b564e118ea14dfcebd54dcd53cb4d97b6b24d91047a4d8da2ce4d7b52844d79e1534d6ec19c4d55a94d4d3d853d4d3240024d1227824cf023934cecf8444cdb980f4cd29cc34c9a539e4c86532f4c790d964c7908424c67356f4c66bf6d4c6436fb4c6249a74c5d4feb4c5452874c3beb964bfb282a4bf779c94be9ec254bcecf654bcb62cd4bb463944ba25cf94b9294964b911dc24b8550234b4aeaa54b48e5a74b3d47304b1c59f64b0d682f4b0410c94aec553d4aead1194ae601874ae425a34ad606e54ac9f9784ac783764a8528774a7ebf654a7e088f4a77ce9d4a6c965f4a393f004a2d230a4a2befc54a281aae4a27c40e4a12d7ae4a065ccc49dfa4eb49d5d0c749d49d9049cf520049cc5d7849ca5cb849b2c31849b23486499d11df4993d89e497faf4f49747dfe496ef34b496de489496481204944371b493734d249361ae8492bb9b549214873491e87b448faa9de48f9122748f3f84f48f25a2948d7cf9348cc108048be63c648bb015548b8042348992d8848909f76486e5464486d3f70484e93c9484c530b484b85ef4841c8ba483dbabd4837a9824836f383482c1cf5481650de4816281c480e4e7e4802d7574801f12747dec9c447dde98147d83e8b47cfeb5447cf8bd947c490fd47b281c947ae3b5a47a28b4847a1904b479635c747906a6947902d584790239e476962ae4764d3a7475d911e475d36c447581fd24743ef694743c6a0473a3762472b4c5c471bdb53470eb86c4703965946fce6eb46faf6e246ef626446edd4dd46e7569346d90f6546d8a1cb46d4930a46d1794346bcc72046ab226e469cb8fb46935a524691c05946884b7746695a4246627178465bd2124654093f463cb09e4637cbd246139d66460e148646038c8345ef125645dd5b4345db9bdb45c398c845b947b045a7935245a066b1459ba0fa457ecab5456a61ef45514b9b454f3d4845424f2945304bbc45194dfd45191da74513e49345114cbf450e489e450856b5450814bd4500578744ff2bbd44f522f844f3927a44e0e7f744ddb4dd44d6da1444c13dbf44bdbd6f44b0725244a7425744a681484487dfc24478145544746d30446a7ed8445b958b44598ba24456c2a0444bb7e34439c2694430e58e442d750644222cfd441f390e4404108d43fe2db643f72dcf43f51f3e43da0c1343cb670143c3031d43c2c49d43afe56f43ad5cfd43a6e48843a2b49643961134439588dc438a392f4379c703436b34464351f8244326d509431e93dc431691c44303126342eb1fe442e4c97a42e2eb1342b46f5742aec6c842a525b6429cc83e429c1caf429b82a6428d7fd74268ea874252d7ac42460f52423df8b6423d289142352fae422d9d8b421a797a42187f2e42156c694206aee241dd3c6141dbfab041d1c38b41c80ed1417a35bd4166ecf44161be9e41591c6541524502412b863741220df54102cc2b40fafaf840eff95e40cfeed840c43c6140b93cb640ab1dc840a58f044098995a407504ee4074517440504373404d60e4404355e13ff913013ff54e703fd2da783fd0a1843fccbb303fa377cc3f94dc9c3f81f9b43f653b3a3f4ad4a83f38c3373f1d52c33f1cd4633f0340603edeb97c3ecfa0ed3eca1d693ec01fee3eb2c9fb3eada2a13ea65cc63e79763d3e6d58463e5aef813e4b47073e1a9f453e0629fe3e0351ab3deb8b1c3dd27a943db39a273d6f6ec13d48f30a3d2f95523d1f15a53d0e167d3d0348c03cfb1f513ce605023ce3a3833cdafde03cd62ccf3cb584d73caeb5f33ca436e73ca192c73c8e114c3c7d7b473c7b595d3c77fe353c5e82513c44ab8b3c31e3af3c31d1953c2ff0db3c2b754a3c2343523c1e1fb63c114ef53bfe27e63bf2d06a3bdf0bcf3bdb670a3bd6900f3bcd9a0d3bc2210d3bb0873e3ba25e093b7fd1f23b7677d33b72afdd3b700e733b51937d3b5091b83b11b4f43afe39de3afb27f13ae984613ad807a13ac778363aa4f2283a78ed733a71dec33a7071b33a6c020b3a64f63d3a5df8103a5a96643a4f3f933a4bdde73a4766673a473ef33a2b8eb43a1409d13a133e3a3a0792123a061d0939f3eda839f08bfc39ea735c39d8b8b239d6304039d1b38c39c7017639c58cbe39bde47e39ba41a7399bb0a23966b9673961a530395f8304393d5e55392c34343924fd3b391d09ba3909430838fff33f38de383a38b5b26238b5491838a0cec938760a0e3874acdd386fbe84385fa1d9384b63a6384603dd382f3102381ee3773818c6d4380d55fd38001ba537fb332d37f9b4bb37f6a88437f346d837e8392137d5173737c17e2037aeb55c37a6694b378c7be33748f45c3746b07a373ab52b3739ce34372eb2943703df2937015c2936de612e36b7145e36b2801836a23b49367d0f8636798c693672e3d7365df78c36489c743637c7e7363791943632fd32362cd1803627119b361ea8a03600a0e1360045f835e5108635de920c35d382f035c64de135bd46f335bc775535b116c335aa17303589bfa43578b35d35772c45355f90b7355d64543548ee82352559373518c17c3511ab3834f9169234e946f734e223c734d8bc0634cf300934ce5d3034ccded634cbbfe334b43a7234b17a0334aadd173485ee4c347f256b3468f60434594df8344fb52234480d63344372883440d2af33ddcaff33c7575733c19e7433bac87333b33dbe33b2d11d33a58cbd339375663391ce04337b09b1335add963350be0b334e58ee334bf6d7333e9fad333a7801330d7f5432ff882a32ee129332eb811632e0bd8d32dd67c232c0af3332a9541a32a3f32f329fa92f328fcc843286023a32580f3f324fbeee3248621432438d8b32235eb1321e889931fcab8031d0a60b31d01d0c31c98e3331c4988531b153dd31b08ead31a83e07319e9f9d319941a1317f13e6317acf1b31772dc3316392f2315378e73152eca2313ac31e31256587311cfe5b311738203107b72330dd043e30da510530b96c5330b3a02d30b255be309a7d193083dcb63069feb030175ff12fe6a4f22fcc42292fb838f62fb712d72f9be4bb2f915c882f8a78732f87adcb2f826a082f7f1f952f4c2ee52f36cb782f20dfb42f1f353c2f0af0b22f09ce6b2eef2fc02eedafa12eebaa552ed60cb22ec4b4f02ec329f62ec0e9e72eb52ad42ea1cc292e91a6c72e841da42e815d1c2e76260b2e6f7c872e6923fc2e63e0df2e60ed6e2e59f7562e59f5cb2e596d8f2e5203032e37c1c12e051f762df722002df31cc52deb45422db54f262db518282dac7eba2d77f4512d5566722d4781412d3bd22a2d31b8772d30d3bf2d1f91d72d1510f02d0cec4a2ceaa65b2cc1bd492ca7822f2c7d1a8e2c7a2dba2c7165cb2c6fcc082c6869b12c6687d22c5da5a62c58e23d2c5484eb2c4a67b02c37bc632c2b3dec2c0574bd2bef89542be71e2c2be3d6e42be2f8f02bcf89282bc1d75b2baf61302b9af4772b7f1a102b618d3c2b60b0642b3a483b2b1edf402b1d841c2afd111c2afa67132adbe77e2ab74c302ab499dc2ab203a72a905cab2a78a90e2a714d152a6b15fa2a33214c29e500b029db6e5429db021529d868c629d7227d29c9fe5929ae862129a3dcf429a08b04298247052974db0f2962d6942946d55d291d11a82915bdf928fb32b928ee9f6428ebc5f028c9f40f28b7b014289cef202888d0a328834cf7286a9abb285df40f285d353028590276284f143e284b0b6c2839f1282829013f2822f1d92820214e28144b992810c2e628105ede27ef02a427d2ecd227ca574f27c92cb627bbb71d278d625027872404277337ae277099d42747f414273123f6272451ed2721cb5e2718438b2710ebc426f1090526ef45a126de9f5126d4959326ccb8e726ca572426bef56d26b044912697a1f7269554e72666d3a926587ea526553432260b0eef25e4a3f025e46c9025db652425b1e0a125a9290b25a0647125913f65258cc1cb255105de254f6673253fbc192539f57c24feec1324efb89f24de35da24dc216c24d600ef24c9745124c20d0124bcef5724b8ff912499e4fb24975c8924816d26247719e6247332712470a551246590a1245dcdeb244adf4f2421495e241f28c8241ec0ec23f80d3c23e5251723dbaa8523c2ca6023bafb2923abec7c239b6282237f73ae235ebc79235645252337365723306ee8231b4eca23156946230be25223082ff922f37d1c22ee1de122e132e522e0bb5222d832d422d51db022ca777822c94e2922be9aba22bc16c222baf11b22afb93d22a80fd822a2e989227e0a59227401e6226f32ff2268d149224b6fc7223fa30e22379997222f7ed62226c4722213fff12213bed22210c0d6220fb5d522080dc021fe391221e640c621d3567821cadab821c812a821c7077121c6661821c4f5c22192f980218298e6217ee049217e6d99217d3545216b4f9e2163b8cc214a75e22148fdd02144dc612136800a212d8bec212c37b52124df4c2121a5ef21182422211552612114633121130c1c210cad7f20dd8d4020d8ca3520d8839920d6c46120c8793220c63b5020bfdc6c20afe57f20898c8b204e549c204651b02042e47320403e3c203cf3c9203516b52032f44a202c9af52021454b2016bacd201337992000cca81ffdfca01ff9751a1fc71b551fb469a01fa69c9e1f9f384b1f9648171f905c521f5d82bc1f5cefd41f4a90811f489d581f44b0f21f4145f51f27362e1f23d3e01f21b5131f17c0b51f171e0d1f049ed11ef22e711ee2e2401eae9a3f1ea8bbbf1ea081711e9558e81e8c03341e73da031e6a2b3b1e68a5f11e5b39ca1e4b39341e3fbb861e3ca9e21e35495b1e2a82901e1ed3811e096cb61df8809a1deaad0a1dea69a11dcc2fb21da0e4b11d96df5d1d8fd7f51d8e045f1d82d59a1d7faddc1d6f22d61d543d041d29d13a1d1be1341d16b6711d164b291cf4c99e1ce676e61ce4f8db1cdafd651cc5e6341cc09c021cbe282a1cbd08bc1ca3ba411c9406ba1c7db74d1c5c18ed1c58b1d31c4b2d5f1c39f5881c3734e31c2747db1c2062891c17e80e1c1486621c0f6d661bedd34a1be5df441be1d7381bda2bdd1bbf3fcd1bbb4dde1bba6a141ba13cc11b9f2abf1b98219e1b9469fa1b8a0f801b8500f31b83c8e21b7899931b768bd11b6ff9981b6d71261b6bc16e1b61f9821b5d5def1b3eb5bd1b368f851b2c960c1b08cf661b070da81afbe6b11aebfa0c1ae529341a9189751a8908181a884be01a83866a1a8036e11a7bfc9e1a7af72a1a7879d31a6839181a5b15c81a4ba4bc1a48da141a40d57d1a3810c21a21b8181a14594c1a072ce219e84e3319e160c819d3091f19d2418b19d05d2b19c8062819bb9d4e19b5afe119a0c43a199ea6c5199044cf198701ce198683be1976177b197107c7196bf06c194b1a08194755b61924b6b3191dbee0190758121904986719031320190257fd18fe56ac18f9f64e18e384c718de3f4b18cdfe9018c682161895129218767b6f186326f11856a6661851b41618512c681843e7d418350dea1829da88180ae96b17fddfd217f8068317dc4f4617d11f8417c467b517b2527417811b38177b1af4177a373f1763848017309ea317287133170c6df816fb954316edea4916e0c8a516d586c816d33e32169af587169999101698981c16856852166670ef1664cd15164e0d9b164b136d164912c2163b298c16296d34162627f21624214b161fc4fa161426ab15f4fa9b15e03b1715decdb315dab36e15b55c7d1584ff0f158400e31574b8711557b92f155530bd153f73a51516c91114c5128614c384fd1488872214845c501481e17e1478de0d1476860114729e581465093d14517ab01450a5811435127d142a8ab2141b0c5f140ae5b514046cd713f5174713f50a8b13ec6da013dc187d13c2795813acca39137f6ef41377477b137376c413394ddb13252459131ca9ef1302cffa12f0936b12e8209312897c5f127f256f125f1e51125821eb124ed66a1245801912357cc812332854121adad4121a2d06120d36df120918da11ea0be911e4e1fc11d662ec11cf630e11c9a32c11c7c12d11bde67511ac78ad118b858e117f4fd71176c2c111757dfd114dc97211490dda1134fcd2112a1d3f1121b959111ba03011173c111116ed0f1110d8d71103d65610ff270510f2eae910e40b6f10c58cba10b63062109c4d76108cfce01061c362104f0445104e30861040e12b102e505e101c6c2910177dce100cb55610034fae1002a2cd0ffc2b480fe23b470fd761a90fc273050fbad5270faa2dac0f71c8c60f668ff30f5fb6a10f5f12420f4c900c0f3d71070f23d7df0f1512cb0f0163750ed6797f0ed3885d0ecbcadc0ec880690ebf9be90ebb062a0eb7143e0eaa8b720e6ddd6e0e64888c0e5a57460e5120b00e4bc3260e4b024b0e3f65fe0de9eb1a0de7be2e0de2bf120dd40d5d0dd400f00dc0dac20dbbdd180db4ca0c0db208d30db194c30dad41b30da2dc050d9ad1250d995f1d0d879d630d78639b0d394a870d30838d0d2d1dd60d1364520d12122b0ce1bcfb0cd5fac70cba73c30cb799a80cb1f8030c9791b20c80bc4b0c7d1c490c785a8f0c721ce40c66516c0c5c05630c3efe0b0c31c7d90c2f9e560c2bf9ac0c284ba40c1bb8f10c12756b0c028b080bfa2ad40bf478d80bf429430bd86bd20bcd154d0bb172900ba243110b96df5a0b81aa490b75af550b6801c60b6389ad0b4f79300b3b1dda0b36faf20b235ef40b2138210b179fe10b0ba4ed0b0afe600b0978f00aedfba90ae4554b0ac6b05d0abf9ee00ab78c580a99cf240a88c9ad0a7a7daa0a75b7cf0a6d36800a650de80a617a3d0a5c4cc50a5b5dc80a59cf3b0a3343280a2acf6f0a1c76e40a0e46e809bef36a09b233d209a05acd098759950985966309796b0b0964ca61096495b809633da9095c45a10951750c09344fa3091d7c5b0918885c090e5fc908e848dc08e78d3c08ddab1b08d7780c08d614be08c3b77f08b9ebad08925734087a557e085e4c8c085ac4bd08498753083eef6c083ca4e60837aeab08291a060805d66707fd727907d7a00907d388cd07b2bf1a07ae179c07a4f6050787afa3077f54730760a3d007498a8c07456d69073ddda407339036072518e2070e6526070b87be0706b8d606f6137106eb3b7006db630106d9292106cd17c406a51b4b0695f14c069224c70689f43c067fb7b306788f69067187a0066ee28e0662b2d3065ffa3d065e1515064a511c062d65d2062b1bdc06298d4f061a4d0c0615ea90060f021805e75ea005d7624205c839f105ab32e1059ed81b057f7013056a1b3c05536eea05412879053963ac0525ede80522dd710513c14f04f5685a04dee3fe04de1ddd04d8d606049de9d00469212c045946210458eed80437fa57043357f4041f20c904182005040e4a1c040b925503e345cf03e0bd5d03ddaf3b03dd1f6a03d8afb403d1b80303c280f30394564a03881a8a037bd5df0343e35503385d97031a8eb80303e78002fe969002ee4cbc02e9401502c2cdf102b49b0f02b091be02ab850002a52f59028645500280972b027d62e5026b4b9902448f9e0241cc270227a328021bc0d8021697d3020e27a301fc71dd01ee863001dedd6401ad487d01748ff701586cc5012d6b810124d37a0123060a01160fe30112ec5100f3e1ea00de4bda00dc24d600c7064a00c596870095c91000944c3f009438420092bb35007eba120075988900626c7a0043c08900114611
  | 7 => 0xffd2114affc3e595ffb89cccff7bcb9aff44114dff42eacbfef13522feed0619fee9a46dfee52868feb73377fea3567dfe9e2058fe9abeacfe8bb6f6fe69dbd5fe450b28fe394c15fdde170cfdb796b7fd9c29defd74287dfd0f6f1ffd0b105cfc867aa9fc7b4d4efc7944abfc36b92efc2b3745fc10498ffbf5870cfb9f79c4fb93a3a9fb8b38aafb59ea75fb4fb8f7fac6d8bdfaa150affa992309fa7e8854fa6df419fa564261fa28c2b3fa1ceb3efa147decf9f96921f9c56f68f9b3d1bef95c9021f941ca53f939eb20f8eb055ff8c5d2a8f85092ccf84d3120f849d67cf833323ff826fc68f81738c8f7ffd5a9f7faf0bbf7e43e65f7cc7913f7a04883f76fa7e7f718556ef6e67faff6e2d510f6b11f63f6a61edff699b94df600474cf5e33850f5e2745cf5df12b0f5af17c6f5abb61af5655c7bf5118867f5115662f4c4ef06f45f7c51f391b679f38e54cdf38af321f3774ddff3353859f310a221f2f18cc2f2e7e639f29d77d3f28df426f28c513af2580117f2087a6ef1d00560f1cd18c0f1ad632ff1947451f0ffe430f0dd0b9ff07525d1f066f921f0529e01f035cad8f02f5963effbfccdefeef11bef3f44bfef2a94c5ef0be829eed30234eece1a91eeccbe99ee506231edee016cedde9b80eddd610feddb39d4edd59d99edcd21d9ed5050f3ed4ef8dced4d9579ed472382ed027f9aecfc0488ecf6fec6ecee86dceceb2530ecbe744becacc9b3ec6f7180ec4f5c1cec476ab8ebe3f671ebbe9cb9eb4fe3e5eb31fd00eb1b461ceb128f2beaed8cffead79502ea9bde08ea4e7a90ea1bd302ea1373d7e998cd19e95e4be7e9579781e94eddd0e93eeccce92dee79e91bb8b4e8f4eaaee8d2321ae8cbc29ce8c53f58e8c065cde84bff4fe84aa357e840df68e82b8087e8298efce821701ce817264de80e81b7e7e2e967e7bf9bf6e7aed873e7864177e7538257e74b0697e73b6be3e7318814e70d1862e6e9fffde6e19d15e6d18493e6c50840e6bec1cde6be32a1e6a75316e64b573fe60d7ba2e608852ae5be95e1e57ccff7e578a25be5397dbee50d188ee5092050e4cca4a0e4be98a1e437bf0fe42e7defe41a2f66e415af11e411ff50e40ab2cce4098390e3c6aed6e3be4381e3838539e37e9687e2bd1464e2ad5461e21a78fae219fa8de217721be1e45bffe1a773bae1979b44e1720e6ae0b74be9e07ce153e070a515e06e3373e04977f3e046ef81e02dfb92e029abb5e008bd34dfe5e4a3dfda7a0cdf732bbedf710855df4cc5e0df2aeecadf286658df03effadeeec3a3dee6c94fdee647e3ded09364deb9cb96deabb170de8f56d0de8cd278de80afb8de6e9a0cde65f0b3de60498cde053c2fde0286a5de0057a3ddcf2a0fddc84026dd749c0cdd449394dd261659dd17aabedd1071e4dd02e9e5dcf45f99dcf297f0dccf8d4fdcb33217dcafd06bdc84b463dc4ffc86dc4a6f2fdc387852dc04dd8cdbcb74d0dbc67facdbc1a6d7dbb1c8c2dbae6716dbaa3820db9730badb784a84db3fef4adb0dbc8cdb0540ccdadc7fa0dac991a6dab431c9dab22c02daaeca56da7f4275da3ea2b0da216621da0ffd98da03108dd9e06e06d9ae77abd9a036a0d995a8a0d987db87d942b506d90c3951d8e94d06d8e0d146d88a5812d85ad2efd82491b8d814f0c8d7cbba4ed7a3648fd7724f96d758ab20d74eca01d73ef300d7096f07d700171ed6f86e04d6bfd2e0d6b7b177d677fef0d6623f41d6469dd8d610027ad5feadc9d5fb37b4d5f6e8aed5f69101d5f30351d5eabb91d5ea7619d5e5a5bbd5c09077d5b814b7d586122cd57fc65dd561adefd560f2e6d55e6a74d55be202d536d3eed5321660d52191b3d51e3007d50e9925d4ff1109d4fb914ad4dfd4e0d4dcae8bd4cabe51d4b90571d4987b2ad47610c8d452ba72d4502ee1d437372ed4260e67d41b7951d40efc65d40890aed3fe4442d3fbbbd0d3e127a1d365f546d3461f8cd33d3e69d3138bd0d3082139d307853ed28a3e29d2165becd1feb762d1e51ecfd1d8a673d1c5ed68d0fecdc9d0cecc68d0c650a8d0aeab3ad0ad3de1d07c2164d0576a3dd054e1cbd0405251d0149c35d01481dad004bd5ecff5e3aecfeddf7ecfcbacbccfc9244acfb5d79dcf6e76bacf15dda0cf12f71dcef6130ccef4bb99cee35310ceda5e43ce93a451ce7e6216ce68fe18ce4026e2cdec3210cde3b650cdb39615cd7ba318cd5db7f9ccfd3389ccb460a7ccac3a6fcc9f0fc6cbf3bf69cbd47b72cbb1a1b4cb8595b1cb6bb7a6cb679991cb581bd7cb4de194cb22bdcbcb12b2a7cb102a35cae23494cac658c9cac22413ca587f17ca3a40eaca366692c9eb5b29c9b00403c9744505c9684a11c93d895ac93b00e8c92c408cc8cf574bc8a501d6c89c0abec8402373c7e1b648c7dadab6c7b62114c79124fac753f61cc6fa2ba1c6c6cf0bc6bfdda5c673c6b9c62284a8c60929fec5d4adb5c58a92e8c57d6c7dc54f76dcc5380825c52c1728c5298eb6c4ff6a05c4e57e4fc4d34460c4a96dbec4a60c12c4a0541ac47737aec473a261c45855dcc4516e59c44fda1cc43400b1c411e8e0c3e93318c3dd434dc3d3a7a0c3d1db0bc3c9dbc5c3c96884c3b01de3c3a84330c39f337dc39dcd9dc37c8161c34f4db0c332648bc32ee76bc2e37ecac2d23e4bc2c9e9b5c2968d1fc28a699ac24ef890c2105e42c1e1ef38c1d2a18bc1ce5303c1a3fb48c18bae5dc157d790c14f5bd0c12faf2dc1105587c0fc5297c0f983a5c0c95d79c0c47268c09e8373c0792bd2c075ca26c055ca99c0228e7fbfe6081fbfbebceabfb2cc0dbf96d0febf8731a5bf5a8b94bf540057bf303b63bf0d9662bf0d5526bef652c5beef491bbedef14abedb8f9ebec00c99bebeb0a1beac473fbe659b71be62f1cebe430d51be167562be0df9a2be063e21be03e0cdbdc78fa1bdbf13e1bdbba4eabd87fb4bbd41a3fcbd3c8d7ebd39158abd220999bd1a1fcebcaf1f9fbc994ac7bc95f13ebc80bf9bbc42073cbbe8460cbbabc8f3bb95c25dbb6265c7bb5f55b8bb5128fdbb2fd411baeb6c04baddd6e9bac610d9ba576063ba496719ba27d2ceb9f47638b9d5fc35b98f3a91b9712dbfb945047ab941a2ceb93f52e4b92bd651b908ad9cb8e35c84b8be4dc5b89fb884b8712315b86a66c5b846625eb843d9ecb83bc1adb81b8104b7ec3b84b7d714ebb7d3b33fb79d3f2db77a0215b7718655b748e8cdb717847db6eb87feb6e3b3bab6d11164b68e9367b67b48feb60304a5b5e3aaffb5cfa80fb5c2d824b52b5dacb50be3a5b50367e5b4f73b6ab4d8870fb4d00b4fb47d698eb44a0cf8b41b12bfb407869fb3ee5753b3c1b94fb3b8a0deb3b246c2b3aee516b391e981b3528c6fb33cd9b5b30e3a8cb2bb25c2b2b7c416b2b2aa02b2b11c34b2af4856b2a1d4ddb2964565b2763e3bb22cababb22949ffb223f9f2b20c5411b1cdf378b16ca03fb133e54eb1207479b116adfab1112cc2b10cb751b0c7efc8b07c0299b00989c7b001925aaff6664faf9ceb26af8b91abaf768d6baf5fd508af4c0fdbaf2c7872af09ed07aef528cbae7e948dae68ef01ae60c860ae56e7b5ae17500fadff2bc9adf8221fadcae95cadbee78badb80d6bad86902cad6b1352ad0f1725ad0bb579ad080ac9acff8f09acfab733acc98007ac7990b2ac786dd4ac4cd430ac22f8d2ac1ae904ac17f625ac0f7a65abf6a68aabead9f5abc9e347ab9d3ac7ab897c0eab7e2e08aafcf4e2aae4710faac9984caa7c5196aa75d913aa110f4da9fa38e7a99aa770a994bde4a969b469a95dc86da94631b4a8b204e9a8ac36ffa8a8d553a8993e1ba87383eea8675673a81186a0a8006ce8a7f61adba799a15ba75bfc2ca72fa4f0a6ff0393a6b8d6b9a6b812d1a66be788a669f0f8a63c9006a63948f8a6285af9a61a5549a61189d5a5ff66d3a5cab8eea5af592ba57e96d3a57c9d18a4c9bbc7a44eb5c5a3fa3654a3f0c11ca37ffef3a349008ea31c6199a2f91c06a2f2db3ba2dbad2ba29ba847a28935e7a2668018a2254099a2090762a209070ca1ea51d4a16516c3a0f89089a0e910bba0d54cb2a0b8b34da0b6eda0a0a9d24ea076c578a06ecc84a0657a03a01c636c9ff727349f9a2a249f93cc899f9144179f6c66c29ef78a749ee9d3889ed173f49e98582f9e8eae219e54e8df9e311de59e1582079dae44fc9d7ae8669d65fa3a9cd3c2609cbc32fb9cb8cdf19c87b93e9c58d3dc9bdca1609bd425a09bd2590b9ba8715a9b9fb17d9b9577a09b5d87199b5a256d9b59bd6e9b598b999b4e27499b4297ec9b242fe89b1cab949af4b1a39adb380b9ad4dfb49ad2bc4b9a8a43e09a7dd4f29a7711079a76ee779a5b446d9a51ec4b9a4cbdf499fe865f99db9b4b99d31f8b99d04e0299a71c029996009e9984f323996784eb9966f025994d21349911b147990f28d599059a7798a96afa9880bae0985b7f6797ba83e997b4708997af02a3977009069760839d973437d1972833a2970bec1696c362e99695e76096369568963092c395ee281a95d02e4095cda5ce95c1250395aa6c209590010395458c4a954221fc952f296e95151cc8950bfe0d95031f3c94ba577c947177da946d7f9c944b00fc9442853c9437c70e942f8cae9408289e93c0f36f93bc86e593a06eae937c6b1d93746251937062fd9325bfb492e8d77f929ddf9d926a830792674474925a27d09249e519922bd12892228cd891cdb29d9190e317918cb10b9148bb4b90cc494890c6a59790acf29390aa6a2190783377905d4540904d21ba9049c00e903ae8168ff6a88f8fccac888fc7ddc28fc683f38f5ef0cb8f4affcb8f4a43ef8f4602ff8f36e9128f2863d98ec371088ebb1d708e9ef25f8e8ff0db8e4d1c308e21e2948d7580658d60a12b8d1dc3d28cee47bb8ce483cc8ccbeb7c8cc9630a8c69b0478c6368a78c56f73c8bdb50cc8bc666a38bb6c5118ba369ea8b81ee018b693cd88b2b3f4a8b1ab0808b17ac698ade42378ad228fb8aa77bf68aa4f3848a9a06c18a92e60d8a5cbbbf8a3c12398a2c2c1b8a07010689acc4b489aca19489a9f21d8995156989745ce4896cdc688944cd528927430a8911aac288eecc3088dcd589882c381f882205cf87c262d3878c0fab877ebf67877c36f58736a552865eb254862c79d3861c10c385fb596c85e8e87b85dacdd385c0c25e859df34d859b528285247f21851235cc84f6c14a84e59f7084d5f8fb84c9fe0784be8a44849b333a84923f4b84898907847f02b78447dd598405259183f7248a83d2dd0783ca6147837d99628376921883474251834462f0832d149283244fbc82cf8c7382a2b14f828cfb58828a72e6827dfca2827dab3d82793c01827536be8226206181e9793d817478d9813d05bf812a4cb480ff09d980a881f08099bc1b807816d580593bb780541e00802b0ba57fe080b07fcf0e277faa61007fa7d88e7fa29b1b7f9a1f5b7f31471b7f1421047eff81937e84126a7e47b25c7e2b9dab7e26ce6a7e0860937dffe4d37dfe8b8d7db88bdd7d8a62ec7d8372af7d79e67c7d401bf67d307f287d2c34777d15e3207d13f5957d0ff3977cf7b52e7ced62537ce002647cd2514e7ca4a4d97c970fbe7c8dabf97c6fb65f7c5781667c3ec6387c1c735d7bf720bf7bed5cd07bd429937b9683667b5b55db7b4ba6697abd295f7ab9deec7ab111b97aa0d8577a9417d67a8853747a72a0387a6e439e7a49ea3d7a151ad679f68c7e79da785279c3ee44799ea036796e9d58796594c3794fba75792b76a278eca45478b59db8789e4174786e73c3786d34037865f80378610311785c51f6783ebb1978006a0a77f7a53477edfeab77dff9ac77dd72e4776d97437749e3a97700843476f8087476c114ed76720a1d766991cc761684cc7613fc5a75f138ac75d5963075b8e8b175ab1b0f7593ac587587d23b756e439c755c20c1754a38ad7522aa4674b94bf174b72c8574b3d62874a2639f7490b13b746eb1fe746d056e7424e9a57420b61273f971d073dd1f6073d4330373d2d70b7392620b7386f77473831a3c7375e46e735a3b6e735437c7734fbda67316068073137e0e73022ce972dbb60b72d9d54272d33a4b72c2652672a736c27289828e72581f9a724d3bf47221fb2c7213f62f71e4950b71dcfcf471dc194b71b357dc71b297a271abfe9e71a79a02717f3b0c71561af471547597714d9f3471325c59712efaad710cfc2370c7a0dd709c601570940e7970813ea270654f677060b1e3704d1085703d9c436fd4a4526fd21be06fb6b1a36fb15af46f85be916f83361f6f7585426f61d9bf6f5e78136f15b9146edc87306e71f5ae6e5f85006e4350966e3feeea6e230fed6e0c7dd76d9b6a136d8ceb6e6d85ade86d80c0566d57f4696d2fa76e6d27888e6cf195716c753e5e6c405cfe6c38866e6c300aae6bfbe2996bc8448d6baa0c576ba569c86b9ebe516b9e57e96b7f41606acb1ba96aadd43a6aa8eba86a8f2cbc6a7c35e86a642edf6a3f5e2869f31b4069f0786769c6a62c69aebec66966bba9693831056935a8936928392368e3515668e0245168ccc74868c7c64168beaa226890359d6844fc7267d5a64867d5826167cd2a8867a020f967472c316717512466f29cf466ca129566c78a2366aac1ea6696b5ff66942d8d66619bd76646250566152daf65e1a90e65c0a24a65a90914659d2d6165866413657ae32165726ad0656763f1653d16e265377e526534075b6505d4936490ab3f647954b26476cc406475f30664736a946455c93064382868642f7a92642ea85c63d4338463b13ac663a2eadb63998a3f6386c82a6362550563448aea63281ccd6316a60e6313446262e12ac262d29ee162b12bbb629158e6628fd0786283c3736280a1b8622997ab61c0938261c089ec6198cb74618d2d566164d8ff6134cc6b6110d51a61016fd560c07a65609c77306084342e6072f0d26044fe3f600307e36002fa1c5fa2e58b5f9fc8945f993f025f6fcc095f6c6a5d5f5fb4de5f50e2d35ee9f0c65ee40e885ee0acdc5ec639b95ec3b1475e85d1925e14a9395e0f647c5dfd5c3d5dd625155dd39ca35dc6b7855d955f155d638b155d3497135d14c7795cd9e27e5cc26fa85cbc49b35c7bd2565c7376715c6bf7cc5c4875c05bf9b78e5be2c17e5bd12d6e5bd029fc5b9a5c8b5b89c39c5b7e17625b75f12a5adfcc365ad6ca7e5aa6a9095a86f6625a7e7aa25a734c735a53d7f75a4184095a2b14735a27b2c75a0ad3ca59f87c4b59bcb110599d59a6599ab6c75980eca159526ea25930f38f5903554758fbf44458cc9c6c58bf92d25883555d5855eb265852d1e25852897a5840deeb5781ec085764cc34572ef68356fec51f56c51d4d569536d756824f48566362df5661da41563f699a56006fbb55fc881b55fb75f85563c61f550edec654dae7c554da559954d3736a5492802c547af4b75477f97a545db0f4544478f45441174853a54bb45387e4d653466bb0531c37df530ed85b5307232152ec893b52c2379352ba13ca52a2d02d528449e3526b2e095248b194522516df51b2bb8951b1990a516e57cc511c2ded50f1b4f950b25a1d507ca9dd5078079f506db2035064b14d4febb8ff4fd32bd04f807d8b4f7691034f6e15434f6a7ffb4f6978214f675b484f2c45294f0bd3204f038b194ee816ec4e915dfb4e67af754e583a574e0d58cd4da149574d9ad0504d9847de4d6ec19c4d3b26d64d30e0824cee65014cbfd4fb4c9966fb4c96de894c67356f4c5452874c3de0264c3821ac4c23c73d4c1da07d4bf8f2404be8b5664b99ca3b4b9741c94b54b5c74b36b8574b2f7dc84b16b7504ad7f6d64a371b9749e2343e49dd3aa349d49d9049ca826649ca1ff549c0a15c49af820d4983968a497c2577489ac617489147a74817eb2948058a2647edfac147cf8bd947bfdeb3478fde52475ec42a475b627e47304668471bef05470420d146da30db46ab226e469041924662ac90463db9b946092fec4606a77a4604841145f37ba345db9bdb45baa4d345b49aa945ac4db64567a24044d6da1444a68148447814554468138b4436e41243db32c043961134436b34464361d79e435b1f61434c9011432957b94321318142fc36b242e4c97a42cabf14428c221e424b26bc424a139e423df8b64212748c41e5992f41aba931417766c4414b89fc413f416741220df540ffa74340cfeed840cc130e40bb948d408c4efb40888384407991044075fd6f4073e9c240495e6f40199c5a3fef9e703fee05063fb4b88e3f94f7d23f7660af3f5b07db3f1ab56b3ef48e703ee9b7fd3ee344fb3e6d58463e19d1b23dd8fb053d7389ad3d65f4923d48e0233d2f95523d1631d13cf2e1973cdeb2f33cd62ccf3cc548773cc1b8d73c8e114c3c7f972a3c648b3d3c494f183c2ff8923c2ff0db3bbaefad3b700e733b64ee7d3b446aee3b2ac5ef3af660ad3ae527d43ad437573aaf14903a077df539f7f3ee39e5c66039d1b38c39c7432d39b89834399d198c399c8be8399767a639908b67386fbe843818f25a3810cc2237d3846837aa4de63715599637015c2936fdcc3436e5aa5a36de612e36c8c79a36c6c4e136c1c00f3685c0263672e3d735d4542e35910bf7358e83853577bacb35772c45351527c034f0ea1034aac7d9342e5d5333f69e9733d8bc1d33c19e7433b2d11d33a73831339ecba3338562b3338541da336b0aa833367cf2330d7f5432f011dd32ce8fe23288af0832685f4a31e4887e31cc8ee731c82d8131b08ead3187e43d316284793160ca0b315e41993152eca230fcec3830f621c530dd043e30c98fa23087834e30803fc8305e2c8c305bcba23058b6253054958d30534fe23049f2853043dfac2ffe1b672ffbc5cd2ff4f9eb2fdb3a5b2fcd518b2fc68f832fc407112fb903ca2fb87d4c2f915c882f826a082f7f1f952f7ed6732f60e5922eac2e552ea8cca92e8b49082e87fe952e82cd482e7f39b32e63e0df2e62062d2e238e6f2e1080cc2dfccef12ddcf1102dd479152dcf94112d817d622d6cbfdf2d64441f2d3bd22a2d088cfb2ce8ef662cde45c82cd669722c58e23d2c5741622bcb83e12bace2b22b7f1a102b6cd4142b61c13d2b618d3c2b5d0ddc2b42cbb82b20a3ff2ad1be3e2abd06da2aafbd052a80ff162a7ad0f62a711c822a4774602a3149592a2ca2b32a2a1a4129f3cf1a29a76c5f296da26b295ce4b0291d11a82901b23228f9135c28ee9f6428df3a6b28c9f40f28beb32428bc2ab228b50c9b28af5b68286a9abb285df40f285c8f90284b0b6c2834514d282a13132826b16728144b992808feb827c0b142276afdfb275c04802747f414273f9ce827394def2721cb5e271f56ee271289cc2705f15926f0b72726ccb8e7267d6e2f264cdcdf2638ce1a2606a53825db6524257bb20325784f44255c3039253d607f2533d30125231a0a251d47fd251b2d6224efb89f24e8900c24e52e6024e1262524cc47a12499e4fb24975c89249757c3248430b2247c5a4524790fd223b52a7b23a325f723a2c3fb23a03b89239a483b2397bfc9235dd11c23428d3e2337365723296cfa231449e42311c17222ee1de122d51db022ca777822a80fd822a2e9892276f81a22401557223fa30e22379997221612422213fff121f270d321e2b5ac21b19b4021a38b122186e376218298e6217ee049212c37b5212bee4d21141e7520a4c47720a3299b205ff2e620420ef2203516b51fe0eae61fde62741fc5545f1fc1f2b31fa4c9ab1f91b3c51f905c521f8aee3d1f65d2811f4145f51f3575131f2264ea1f049ed11e993b521e90bf921e7eba151e7072e51e45606f1e350b2b1e0d7dd11e0ac13b1e0939271e0502111e01ae951df6b55e1df42cec1d7f03ba1d5f749a1d1959d01d00acc41cb1c7031c9b49981c9406ba1c2062891c109ba51be5df441be44d481be0eb9c1bdd3f0f1bc40c9f1b61f9821b55fd861b0965c81aa8e0621a87291b1a5c8d151a4ba4bc1a21b8181a1e126c1a12396619f7c6f519cf2cab19bfddc219bc7c161993d53819914cc6195483bc194c07fc192224c218fe2cf918ed2cb518e7df1618e384c718cdfe9018c609a518b48280189512921889d76618767b6f18616f341831269417f7cb4417cda9f3179575d2177f5a6f1776deaf17638480172f8a6b172daa5f1728713316f0e05816cc409e16cc16b2169721331693bf87166439771631324f160f213615decdb315cca3de1562c64f15411dab14df30f314c384fd148c2b8d148a4c8f14729e581465093d14463983140cc2c913fe8f0e13f61b0713cb986613c2be7113a8751f13819f1f136de83d13656c7d131cae25131ca9ef12df6e2612abfefb12458019121b550711d34bd211d26a6f11c7c12d11a55d2411a1fb78115e3c11114b8eb1111a52c6111380af1103d17b10e4063a10e0241910cb1a1a108a363810854196104f0445104dac15104a748d104a255c103c098f103b50770ff3f1960f4a889c0f4594f90f0bfe8b0ec2c2cc0ebf61200e73140d0e59e4930e3f65fe0e326fb40e0a0baa0dedc79a0dc1d9a00db194c30d9be5450d995f1d0d89b7ec0d706bac0d3ad22b0d394a870d12122b0d08a2550cba73c30c89d3150c785a8f0c4525520c429ce00c1d45000c0905950bf2422b0ba4229c0b4e681f0b36faf20b2911950b2138210b022d870afebbd70ae276ae0a4855be09f96ffd09edc2eb09d0010a09b9ee4d09aa8a3c099ced4209656619095ef97a090fa7d308e6cffd08c3b77f08810fe6086a811b081f932f080e8b0a07e566a8077fa47b077f5473074c47e507498a8c073b9ca906ed449f06e5c9e806afdf2806883373067fb7b306786b460662b2d3065ffa3d0636836305f9b95c05d8828f05d52af205ab32e1052ee698052b84ec0525ede80505c8e6047f262f044fb071044bc9990437fa5704045f9103df540303abe271037bd5df035cfcb00304c2d102e159600269d956022e684c022b06a0020e27a301f6e51301dff00b018a93970160690201552f99013dc4010134bff301323781010a676b00eede4000e0534b00dc24d600bb81aa00b2c1660092bb3500272f670021bbc6001a553a
  | 8 => 0xeeccbe99e84aa357e5092050dfe5e4a3dc04dd8cd9e06e06d6b7b177d1c5ed68cee35310c54f76dcc24ef890bf0d9662bebeb0a1b8712315b60304a5b5cfa80fb3b246c2b3aee516adff2bc9ad0f17259cd3c2609bd2590b9ad2bc4b954221fc84c9fe078099bc1b7eff8193796594c377f7a53473d2d70b72dbb60b72d33a4b724d3bf46d2fa76e68ccc7485b7e1762506db2033152eca22f826a082e63e0df2499e4fb24975c89233736571f905c521f049ed11a4ba4bc18767b6f1465093d077f5473
  | 9 => 0x73d2d70b
  | _ => 0
def PT_I : ℕ → ℕ
  | 2 => 0x212
  | 3 => 0x18202000004212000009332000004230
  | 4 => 0x1b42050000443150000243240004c42150005632250003e821400034a3320000fb3020000e82150002c220300042722300048e2140001072140003eb2130000263120002b231200008d21500043323100047a30400024431300030420500065b2150002b93400001c92150002b82140000b921300064d3500003e72050000e620200021f2020001b22020000ae21300013121500004323400046a22400016e20200030d21500008b2130001a723400066731000048730400009f3420001a93030000553310000823020002753130002a422300012c21500027a24200015523000039135200013f2130000432350006623510001312140000162150001373500000ee23200005522500007d2350000b53500000f93240000e73420000e63310005b82230005632240002ad205000030000
  | 5 => 0x64f3610009ed216000189213000be03600009ce304000702a03000d062060009d62600000d52140001f4214000e9420300005f360000ca4350000d8d35000039620600106e20500045b21600034d34000095d331000344361000cbd20600006a301000ce3215000c112050000d736100003c360000556231000d1b2040009ae260000c5034100003b2020000a6314000e55a130000001010003f72020000c2361000f0b2040004ce21600004b211000391216000dbf3500006202500000062160001a02140006b7340000118210000058312000057331000580205000c23303000316301000cae2350006b93310000e0260000b9e250000085314000766303000204216000db036200002e211000e593630007643030004f3340000e813400008d12040000293010005eb25000014a22300071b204000a9a210000f81204000a3a23100025a712000051306000347205000b9e2600000ef36000050232300121724000012f2520001be206000e7c204000055342000118215000e83624000b3b360000705205000f4b206000270321000c1c361000011206000c623400007a83600003f536000010121500040f3300004b3b0200020d2310003b1340000c4d360000477350000ad53140009322060004a6226000d26750000031210000acc20600076720500029f36200083b36000066620500039121400001132400022136000011a2150006f1360000bcf2160004b92510000c12140000bf242000019360000948305000164206000ce2360000280215000ccd223000c562050000b626300033222100025b3310009c62600000eb215000d26b020000e621500008e203000fb03510007f53600007b86120008773600003693600000d52150006b7305000b673040002253400004c5330000d7a630000fd6204000561215000739205001213204000ff020500038b204000715360000066223000238305000415214000d7621600050f6030001ab350000336362000521350000ca03620003bc713000fd5350000048263000ac7205000401206000c0d250000fb82050007e9206000db7205000e182600007062050009102040000fb210000b723500001b13600000d73510004be32100052db53000ab6350000b183600000022250007f73040003b3236001036204000563360000667a13000a8e352000e8a2160009883610009fe34000066c340000e513040003e63600004f72260003bca030002c036000007c360000163360000e9420600027e3610002e52050002682060000e720200056f3200000522500001c82260010282060002553600001352100004ba21600019f223000498226000852260000795360000b8b20500019f225000aaa214000eda20500030e20500010623000047e216000a9a215000f94230000e17231000164205000948360000043301000a8021500003e30100028c735000bbc206000477360000b393500001c2303000c492300005e12250000e934000000c3610001a82300002f3b02000bfa3500005f52150009a12040005a92600009ce350000e2e3510005f52140000d6341000201301000dcc2350004803600002ec20500022ab01000c312160000073120008416040000b82150001ef2320001dc2060009bd2050011412630000f53610007d1216000415216000ae4340000cf7204000e0f361000be53600011d3260000fc83600010332060004ce2140002ea261000d8d36000002d3300007af2160004012040003b52060006453500007a62500003ab216000799205000732205000e99350000753206000dc6206000bbd3610003532150001861000009dd215000c78350000ce62060008833510002be263000ee0204001194360000b0420500063d2060002f936000004c330000d502050000312130009a8224000a332500009442040000a1214000335304000fb4a0400091e3600001c93610002592050002542150011bc3300003bf2600000a93400006f83050000b82100001b2a03000b1c360000fea3050003ca2050001352150009d020600035b2230000643010011cf3500005b7206000014350000a813400001162300000342030000792060002f43310006f92300003e122100062026000003a203000dd5240000c95360000b4a20600043b204000cb9206000918360000bb825000050b2150000b42100007a8350000dd5250000ccea31000a112060000f431200118a360000d1523000015821300005b2040000c024200002721200002c226000706204000e2e3410002a83210000cd301000b6b2250004926320001a02150000132230001442160002c63610008b0a14000013226000c822060005093600007d3350000b7233000075e100000c6d2060004fb3610000f42140003c0b20000b9da0500034223100004c310000504205000884340000aaa216000c4c205000cd5250000a7c36100088a20600045f2140000cd2040005f034000045f21500083d34100086f215000c562060002ae2050002c12160005c32150004552210002eb22300029020500044c20600004320600044c205000ced215000d8c3400008bf350000a512060002042150000463010001582610001bb3300008d32050004112300000f02020007f73500009f43600005612160010462160010ee340000404215000daa20600075121000000232100010d2210006c530500118a35000000a2020006f13400007e5353000851205000cb33600005b72050001e62040000772020001bb3060000ef3400001ba3040008da304000fd93600006f83600000eb216000c0d24000055e2060005fb2050000e6216000e1c20500030d2150002802140005b423000054b2410005a17100000d521600026730100108b36000091e3500000222300000422030010b3360000232216000d062050000e93200003303010009dd216000374a25000a542040009ea2410005ab20600087661500013b3030007e320500020a34000023d2050007b035100016420400107b331000f1434000003534000009a3310005e43600002cc302000e33360000167340000587204000479350000bd6210000fd72300000992510007b920400076720600079c2040012142060000363500000cd20600001f202000e6a3600002cc2130005e03230001f421000079a2350001aea03000be936000041d206000cb335000028c73400101c7130007183600000e720500000c301000a6c313000b3b3040003f7260000020320000dea2060007a2b20000dd7362000331216001040361000007212000c0d2600010a5304000469241000dc13500000113130000ac20200031122600086f21600038b2030001c4204000311221000034201000a912130005f0360000b942050000de2200011c0204000346360000f9d26000025634100041a2060002063500006f53600009012260008b0a1500079c2060000d4202000bd72400008d83610005f035000011a2160003583310000322050007d8241000fe136000005f303000f67323000a1a20500010d226000a56206000b723400000b82160009d0205000d57206000436350000a03205000e94204000a08360000dc62050002bd205000a88350000071303000e1c2060005eb2400000683140011853500000323010002a92350000f82160000d120500063b3400007d12150003a73400002a92310002732310003e633000009f20600000c3130002a0205000bbf2500000443140007de7130005e33400002f220500040e360000d7a620000db2260001130216000db72320005ee360000605330000dbd26300084f360000acf23600007b22300101ca5100092b204000cd5240000d343600009eca3100054136000001d301000f4a215000532302000851204000447234000f5436100013e3610007dea5100070d2600000b433100001e251000c8c2050005d2205000b9e240000dd333000039e205000c7f20500091120500050420600117b35000095e205000667634000d50224000d5020600015224100098f226000cd526000118a3400007062060002cc3400005a834000100a2060007ed360000b2036000083b3400005d22030003713050005f5213000205206000858260000c222340006e0350000bab362000b4a203000146360000033220000fd02060007ba2060007a1206000458302000009216000d352160006f83300005493530001c33200005b022500091120600043a36100050630100057e3400005273400000363400007d72600007532050006372140009fa2600001f93600002902060011f820500053a3040002df1010002242600001316320000f421000056e2040000631000007392060002ac206000d7aa0500013c22500116d21500012f20600015e34000073220600012f20500032330100116e2400004c835100003c3100007542060005f52420001552050011cf3400008f92060004d5360000d2235100063b360000aee3610002a23600005f62310010302600008922250000882020000123610008b0a020008db350001185360000ab4360000c8c206000fcb340000a707350007a6260000492630000607204000b6e36000092e235000dee360000b69260000f81203000c79206000dce20600043a3150004e133000046835000100a2030005f83600000c1236000664223000c2d26000045835100069b361000d86240000451350000b7720500081d3040000363600005283500001f6314000568206000e7a2060003592050001d720500011120200077e21500117b340000a5a3600007e02500005ab2040002bd20400107a2060008653030003713600007d8205000fb4a020007de714000e7c20600001230100034c261000e8736000001a320000249230000f302300007f92310004433610000393100000b336000017934100071136000022a7300001f33200010332050011b23050005bf3100003c3304000dca2250004f46120001063410008b520600097421600045f2130007eb2050005fc350000ad7360001027303000430205000e7a2050002402020003de34100024c2130011f436000044b204000aa33620001702600007be225000e87350000fbb20500100a20500030ca020005f3362000b5726000000621500055932100041a205000c4d350000820260000b77206000492b4300028234000085d205000df13300001e62050005493630005f52160003592060007e9204000dea20500077e216000a18221000eec20600068036000079c205000f3f252000212a21000eda20600032b2050008712150001d02040009000000008682040002993050002aa215000c673400004773040003bf204000bfda140008da3030009fa25000087a3400007422050008b52050003362050004343400003303610007e9205000bdf2040003df2050003233610009ce360000f9c205000f3a2500009fe341000aed26300044e3600007ed303000ae2263000656a010010d52500001012160009f7205000374a2400050420300089c6140000d73010009a223500029a224000338351000b723600009bd20600049c3610000593200004243600003702020007de6120000bd314000257205000e82213000a1a2060006ec3400003e32150000cd241000779314000b5d361000e7c2030000aa2030007ac23500090d3600000f73310002953400001352160009763600006f1350000b4b3620001532340006f834000070b340000147214000b82360000170204000f14360000e3e3600002dd2600005e430500051d36000094d2040006fd35000094a221000059360000a94214000726361000fb4a03000e3422600012b2150000e3b01000125205000dce2040005d22060009503250003a861000033b2150002f534200040a331000331215000679a010003f33500007c52040001c93510000042010004c5363000942361000027210000311225000ee02050006e32400002c635100040336000063c2360000762020000282250009193610009ce3030000422060005df313000a11205000a1822500066d35100037b216000a1423500011f2130001d63020000bc2040007b86130002e1204000273241000e7c20500058a20400071830500039f3300006db2360005042040001af3320006d222400004430100040020400063d20400010e2040005cb2600004fd3030002b522400049263100045f21600013b36000042b2040007423620001a02040002782060002b161000006f2030002a02040008c23400001e73600003452240003bc71200006e32100112f330000479360000bac2060001222250008a225000063d205000d0b350000a397150002213500001053500005eb2600003ca2060000f8214000106206000315261000e982210001ca35100059a205000580206001036206000371330000799206000d3434000004320500058a2060001ef3130001bf205000291301000a0c2500002a421600082e224000ad136000103620500106e20600039e2060004522040005682040000ca3300000d2324000171332000e4c2050007f7360000ac72060001673600001a0210000613235000048230000d06204000ce62050001463050007fa205000558226000a84216000374a2100009b22300099a3630004a7360000772361000cceb02000a5c20600017b301000ba62060002242500002bd2060007b8714000b6730300034e3500004c43600005cf260000e2b36000080736000014f35100057120300028c6310002a0251000700206000ca13600007f5340000746352000a5a35000022a75000028ca210007b520500004035000017d3400002f3b130004593020007ec3600007863600002eeb13000b9220500045421500010a332000cdc203000eb03310008b1260000dd526000013163000000721400003c330000082302000f402600001153600007062030009f435000013e35100007f20400008530100020a3300001572030002e821000009e3300001c634000009a33000042d2050002913510001be2050003203600010302500007502050010b3305000009215000b1c3500006db232000b9220600027b3610005472600007d82060002de3400003e6350000a25360000c7920500013c22100089b360000c04360000a3720500012f204000a84215000f55260000656735000a342030000a633000099e2150007f7303000ec32600004542160007542040000d032300008e3510001ae6340003b52050008bc3210000893600000be36000030c6140001913500003132060007eb20600082e225000d0e21600080c26000117b3600006fd325000374a20000a2320500015e3500004882050011172050005d220400071034000004d20400050322500020a3600002b52260000211030007fa20300009f2050000c123500087f3400005a50000008937130001f63240004092150000432020000bb2150002a0206000d023400000b22240007e3206000125202000cce750000afc35100031f2230003ef20600032b206000f0b205000dce2050005c1735000e87340000c6f2600004033300001fa32000098c23600090b362000ceb20300064e2140004843610003c0a3100064823200075420500065e324000daa20500007c350000003634000122231000a08350000bc9206000705206000377261000bc220600001235100014f361000f14350000046204000b1c34000046920400071336000000a34100020b20300041d20500037b21500059c2160007ec350000f7d2400000a1210000e193600003c721600075020400022a6340000f92310002ef2050001f7213000247b0200034e3600003d235000052db010003e9304000ba62050001233010001b02200000bf2410000513400000bb23400037134000037e351000d572050000b4234000f8120600039620500061024000076c216000b7d350000004202000a0f3510001153500000092100004b3000000a9421500038b205000492b530000912140004a50000004d03010001673500009c03500005bb20500047730300047e2100000e72060011283610006072600005b83400008543600000bf20500068a263000bd621500083726000045e361000fd02050004433010000a63400010ef2600011e834000091c20500076830100038f34000113b360000443315000323351000cc22050000aa205000ed5250000ba122100013c226000316361000a14236000855205000ebf20500051b303000f0f20600119435000005b2050002b520500055e324000c4636100005b20600012e340000db934000029e2530000252010003502310005bf35000009332000091a260000dc13300007cc3600000ec36100007b2200001316340001bf20600004220500083823500019c2140004feb210004b3b530004882060004a5b53000241205000131b13000614235000d3b6300007a2a31000e37360000d64232000c063500003bc61400024a2050000bb216000f2a36000076836100036c231000510360000dda340000237216000239340000b8b2060000e3614000506361000985225000a4b20400026632300027e3410002ae2040005f83500003b90000000aa204000fd62600004a6221000d8b3040004f6362000913216000105360000a593130002a7251000232215000c5520500090e21600013a3310005a022300055623000020f216000c05241000255350000071360000468360000db935000006836100020520500013d215000ca43600000583620000573610001f53600007f12050002cb20300011033100013f205000c6c2060007762160007e32040003740000000ef31000012b2140009632630004a5b420004ee204000436340000c6c205000ee020600029932000084a351000c32205000b4d20600088336100019a205000900b020008da350000c4022600015e3600002832360008d3206000c402250009502030001d720600033034100025aa1300032334100024e320000f86260000374715000a23206000a112040005fc36000075f2060000aa20600020a35000025e2350003163410005562360004b8360000f0b206000516240000772301000a29215000bc9205000f27361000eba330000066203001102350000bc22050000a42010002cb3620009ed215000cca26000017220300011534000067e20600008933000042e3610008e924100038b2060002f30000002782050007af21500010b205000fb4a050007562600004b83500002ee0000006a63600003ef34100007d2150002e9000001159205000d023600006f221500046c204000a27321000f0f20500047d2040001ff22300030e206000003b130003b323500083934000030c73500026620400040e350000f6d3600002f22060003443510001a1303000666206000c66360000e0d360000144215000a2921000057b2040009682600004572310004a62250007d72040000f82150000df2060000e42250004d8260000505240000fbb22400047b350000aba30500098522600036321400082e226000eec2050006202400000c82050000c6206000c233040000503020005e636200016732000065e20600051035000004220400025a0000007d33600000ef350000dbc2050002383600004f635200001932000019c2150003503250001192040002a23500011f2306000f3a26000063e205000b262260011e8306000374b5300081334000086222500067e2050001dd21000020f21300095d3230011cf36000041e2630008422060001e62030001a77300008642050000f5351000b7c23200027f360000db936000056b3500001663310001c4260000806250000611236000076204000eba3600009772510011943300002cc3030000d120400029f352000fc320600037e361000268205000b0525000091c206000a35361000401205000330351000b45260000b17361000259203001127730000f03225000e4c20600019d3300001f5340000db320500047b3600001ae000000b0736100063f2400003d635000000621000025e2320000bf20600025b361000a9a21600038b24200019e0000005c0226000316351000cd62140004363600011583500010ee3500003b032300115920600000724200083b3500005442040008da36000037322400000a22600074421600037f240000cc22060001e620600022536000019c216000ce2340000ca323100035d24100070020500059136000038f36000016900000052da4100036b261000e282600007e9203000b9d620000c1730400063a360000acc20500075a223000228206000df43050002a421500064f3510005fb20600093326100008e235000d3ba02000b05260000563340001036203000283324000826323000d34350000131b530003c223000036321500091321500011a2100002563420000a93500004ae3610005a83300009243600001b13500005d7340000d8f36000010d2230009883510001dd21300007c320000313205000650330000118216000f8120500007d2160009dd214000a512050002ff26200028420500009b22100077621500084220500076c215000e942050000f10000002cf3500000222310000e80000000242010009d420400000a2030002e2263000f4f3500004f52140000be30500071e2300001633500010a5360000d8b3030001c63060002432050005b8350000f1636300027e3510002ac20500053a30300100a2040001c63240002a9214000bdd205000b4d2050002b6261000fc32050000a50000003472060001be204000e8521600057b205000f0b203000b042060002ef20600109b215000f4f340000614236000d3b614000284206000e8426000025a213000b9420600062e35000059e360000dbf360000ad936000017f3610010012030001dc205000c30203001127750000610260000b48205000d76214000a3720600075420300044a3600000862020005bb2060001b52140000300000003e63400007672040003b52040004f12300003007150008b0a130003ab21500106d304000ebf206000259204000254214000d8d34000010d225000df43600010ee360001194340000594331000f4f3600010d93500009f720600001000000000f00000034e340000003000000bb22600003d236000063d203000f03226
  | 6 => 0xc56040001ac340000541e51000006103000729b60000226b500003e321500003a36200009cb600003eea300003f6a500000f5a150003412320004a46040001b1a410004fbe320001447320000763700000031000002d2b600000ba30300047be3100000e2070001a9b6000010cf040000e720500073c604000071371000503a04000205b6000021c37000004421000077a2050004c310000012937300059f63500005721400004db4100027f25000013b7120001516060000e120600001522000058423500013021000027d2710003855000002ac6060002b42030001af2030001337320001cbb600000fce1300037a2400007ac60400041ba5000002c35000010760600010470300004d720000057a140005dba600001c2b600004f47060000bf22000007e33000052c370000385e500001a16020000e3223000541e240000c5b6000013923100018f37000017aa610007ac606000432b6000018c3500000b12730004c01000002db61400005d37000012573200000030200054d3600003c4a50000758b6000005b37000028cb5000010ce500001516040002746050006d210000047be030004d47160002747040002613230003d62060005443600002322070002c9205000363b500001e4b300004426040000252100003362030007622040006b8f0300019ca040000cc60300038f100000431e540002f1b300003d237000010ab0100056a225000532313000151b3000008032000043e3300000036040002d36050000ec207000361b5000054a6060001a8210000541f410002c12060000b92310000bc2070000f63730000d83600003a7206000701a040003a6205000445205000458a5000010ca04000432304000541e2500003f2030002832300001be3030001047140000feb6000050f36000002571200047b5030000976050001ddf510001f1b5000030ae500002bbb400005582350003ce3400003a42060001e7f5300062b20300059e20700038f630000215360000390a400002bb750000276303000667b5000009326000002560400043620600041ba600004e43600000aa2050005542210000052300004ffa5000054a60500042220700050fa600001e7502000205a50000207a5000016fa30000517e530001cba5000008a273000255b310000e330300008926100078e2070001df1000003ac1000002c12210000d93630000e730200001d6040000862730003173700000eb7120000b57060002db6360001432040001543700001dd505000474b5000021b71200047bf2400001d1000004fbe4200007724100053320300072970400055170500023760400003137000017aa510002b720500065fa600004c3b60000431e31000385f500007291000000b67020002c260600077d6050006fc36000034ca2600044d203000434b4000044210000050a31300042bb6100036c20500007e2300003acb6000034ca2500008a2050005073630001393500004c060400069870500036c20400035d100000784f40000135370000524313000109340000797f040001ebb60000541401000513a140000203700002862200002322620004fbe5300073376000001e35000055c704000094a060001a97120001a530200052c21400041b25000029db610004637040001e4b400002d0320000060100000022b30000517e040000ca3020005c4604000285b6000064b32000035e2030004f6a0400006126100022eb210001cbb5000010ab21000123370000551b3100010233000047be230005f8606000005342000014370000013370000541f21000398b500000123600001ab2230002ac6160004ff6600005e7b400006f06060006e120400072c2030005096040001b11000002b960400007d1010000eb605000016220000199b600004fbf3200034720600071420500047a30300021fa4000010eb600001c82300006d16050004fbe5400043150300010471300003310000051321400022eb50000762100000254a400000256020004fb1000001b0b500000a873400014f2370000092400004bfa60000541404000541f5300053a70400047be430000fe36000050f7500001e7e520001e7505000784f5000005c3030004a3b600002db705000377a40000363b600001c936000026d70300010d704000738b500006b84030000fea1300008e32300003f27300042eb300000572150000792300004db2200004587500000183030002cb2230001df6040002672120001e71020001dde250001dd5020003617040000443130005c9100000057a15000274b63000431f540006e52250004a2100000311a050005f27500000ea37000009471600008332100064a3040002d3705000180230000084a500002c271500017aa310007925000004d33130001dd1050004776030004d23530000e337000002ba40000060e130002fda0300007636000054f501000784e400004ec3130003ddb6000007136100022ea500001c26050000492030000242300000036020003162230004f6a060002b07350006b8e540004fb402000073a400000c610000064f1000001f1b3000036923000029bb400002ac7120001e7e410004c53520004c43530002efb600003f5704000163a300001d1341000055b500000431030000b0a3100004a3030002d37060001e74050003dc30500050fb30000213a500002136040006933600000ee100000797f030004713210001092320001077040005415040005f310000021fa600000fd6140004ea2360006b84050002fe63200025ca0300041c6030001dde410005923710001e7f03000431e53000073a6100005a70600040022500005d3600001cb2400000e23030003f722000002e2040000ec2060001dd40200005b3400004fbf520004e022500026d61500072532100030b20700024360500016fa600002722500000663210003feb500001d522300016933000014f2310007a7b40000482b500002812210004db2250001712030000a5b50000698b600000ec3020004c7e0400002c1030001c6203000166b300006147040005c46060000ec22600024360300039bb50000423b60000729b500000256050000ea23600047be53000003a5000039a2420004a26340004fb4030004fbf4100045eb50000431e43000427350000517f030003f6a4000015b23200011a3030001cba30000114203000438b300002c9a05000284f500001e7f5200077fb0600025c10100031f30300034c6200003ccb60000431e030006d260600076e1000001d2606000345a5000010c4000001207030002da21300054fe040001b06040004cc6260007847500005f8a050002e020700010ce0100046b10000001732300048a3520001ddf250006b8102000627a410002e020600015170500066ca420007182300002216130004f23700001e75030004d461500054ff050003dda400000962040005c4204000255b500003e23300004f4b03000765350000557b600006b8f4300010cf2300055b3710000313600001a3240000060f040005137160001a03130002551010000b670500000d10200047b5000004aa2130000fe70200047be010002c7b50000084b6000016f71500039ba510001df6060000c323600042d3700000b92320001d260500003422000001d7050007606040005092040001ad2630001c270400010c1000002b92040000b661500016a7120000b43300000513230002c7a400001c2b3000026d7130001b1b610000336040005baf5000047bf43000443b400000fd6040002cdb50000260221000390b600004d4616000792f0300002036000066bb5000022d313000097704000147a4000001e34000042eb600003eea600004fb5030002d2a60000458b5000000c330000263303000080a410001e83210001e7f1300050360400010c502000627a40000443660000513b03000345a600007aaa600002dbb21000073b200004ad6150000fcf530002db3600000f57150006987040003fa20300050f73000001d301000166b4000026d7060004d4604000004310000255b21000695a4000018f27300074337200002423100016a1010004b520600053ab6000042630300009e2310000143600000133500001302030003dbb4000039570500001d712000361304000377b600001e4b5000055422000022ea600000fd6060006b8f5300034125200055161400047a3130003c465000077420300006337000020e6030000d924100010820300022f3700000c5a600006983600001d21000004be100000147b500006f0605000065a43000010222000555f050002c27160002c96060000f5610000055b300004413200004beb600000583700000912260000fc50000071d7400004872100002131000004fbb02000690b5000042e7400000a020300030ae2000054f40500044aa60000073a500002b3a6000072d361000058230000513101000022a50000051370000738b600001cd36000044635100014e1040001e7b52000055a2100028332100072b3710007206040001b8b5000054f5050001a9a60000361b04000431e2400047b403000087b600002ad370000205b400001353310002ac716000199a300001ab23000009460500050fa4000028d20600028561300013b6040005dbb600005f8a0400021723100000122300001910000003d33000004da510001602630002d3704000003b3000028d2050007845000002322050003851000005143720000782360002872270005dbb400001d420400009622100000533000007f230000022b5000027a63200070c60500014b331000695b600004c7f5400030ae510002872260006b810100030af4000021fb50000458a6000013370400050e37200042d321000017303000731b600001d2b310005171000004d33230001441000005e135000047be250003c820500022eb400004c750100003a3720000b120300020432100075b2730000bf320000595304000701605000390a300000ed210000431f430001482210000fd61300021a70400044d303000055a30000563604000541f0300004db200003b1b30000097b6100010eb300007626060003c42500005ec20400056a2060000d173500010ce5200010c5050002582300004b7b5000009a3010002723030006ab230000555e030004f66040001c62040004213510004a833000002c36000013a22300016fa2100047b40400047bf5100021833000043f313000166a400001633600001ad33000059e20500045835000053aa5000054f1040001b861400010c102000060f050005cd6040000c67250001182040000fc50500014a30300016c20300021bb6000003ca0200002b10000041435300013370600033a10000049b76200001f206000443a60000080b4200008073100005023600001d7150000ad350000125b400002261000001093410006f0604000144705000145320000690b4000012626200040e35200003733000039ba410001e710300033f1000007a7b500003d52030004ed3610002cda3000021a70500040435200054a2050005036250005ba100000339e030000a5a600002da22300045da3000041aa2400043022400046b60600077d606000231360000207a400002182510000d17040002c21000006b8e0400003e2300006167040002c920600010ce430002e620600003e2360006d220400005e6040002cda40000140b30000422205000284e4300053e2060002b3a40000391a0500010c4050006b810000000a2030004314030002c26040002c12070001a9a5000010327300039120500047bf0400026d7150004df30300066ba400006862200005cd60500047bf23000080a600001a1b610000e72060006c42050007a6b6000030af4200050fa500000c6715000094a0400028cb30000503204000171223000060e04000390b400000e12070000ce3200004e02270004c7f0500047b50400033fb60000442a600004b6203000723b300003a233000007e223000163b5000003c6030000d3b100003042070004db22700055b27000041a224000431f230002dba61000060f5100035da600004182350000ed2610000b571500028450000065e604000551a610004a3a5000054db500005f86040001dc2200000d1b0400070160600030a5030003486040004ad7040001212200005ce2500004fb5000002fd605000398750000517a040001cd37000025b231000438b50000792e50000398b4000045db3000040922500017e20500044a70400005771500018320600010cf520002ac70600016fb5000003423000076060600021b60500043140400013ba50000551712000199a4000016fb4000047be0400058d20400003b21000017ab410000d72730003983500003c77040003eea500000ce3300002db76000017d20700041c6150000605050000ccb600001cbb2100021fb4000050f7400007016040004c75000000d3a500004393030003c53410004a3b40000792e030000bc204000003704000284e230003de36000030af5100012a30400033fa600001a1a600005c420500028f323000009330000398b6000002a60600015160500077f10000056e35000072d71500041e20600042b61000044326000001f2050000576160000412060006933720002b9a0400028ca600000aa2060004aa2160000c42630005cd60600008410000033a70500002323000005e73500028cb6000043e2320001a621300045eb6000068127000002ba6000042b7140000812040005d537000042e3400003a620300050fb500005eab610003883230005cd10000001f30200004b605000284e51000690b600001e7e4000053aa51000226a500002c7a5000038fa600000782030003e32140000c57040000312230004bf60400063036000055c70500025c61400072a2070004963710006e0262000083301000144b610000fb3040000102200005dd305000431f530000c510000009d203000330a60000083221000012b210001c210000067e1000000731000005ea1010003c5a6100001521000030ae53000555403000221b400000132340006323040004315040000ec2050004f62040000d162400003c7050003e0705000488303000727b5000004b704000794100000385e5400007132100010ba5000054f40300008a20600051eb60000033b60000432b500002c91000003cc1000000773320004ef20500055ca6100028cb4000004d7250001dc32000003030300046aa030004d41000004a6b4000009c7300001336050000c66030003833300005426040000197040004cca300000803310000813010004a4720000438a6000022432100067e750000385f2000001960400037a341000093a4000070120600030ae1300051e100000274a600003c5a4100000730200047237200039935000014232300000e3010004a261400073ca600000037020006c0a50000463b50000390a600000b26030000fce5000075e205000104b60000005313000538716000330b30000385f410004ff26000011820500011720400033e3020001a83210004c3a6100011b2070005a96150002673200002812700000d1304000003b60000723b600004b7b3000052c3600004b860300056e33000014460400054fe24000107b310003a72040003a6204000443a500005ea6050000ebb60000140a300007456050003c5b010000601050004c7104000377b5000016fb300003a420500004d62400000f3210005c420600003c6040005a03050000f8203000482b4000017330100054a6040000591050005c9b600000752630001a1b60000738a300001b236000054f40200041437300050fb400000196050005baf300000ad370000474b600001ee20600010e10000057876000018b2410003413500003f660300038bb60000616b500000b0a41000284f42000319302000019716000057216000226b6000040e372000762a050006d2206000541e030003633500000f633000031a213000723b500001b1a030003d6207000057a160001831000004043720004f62060006212600000eba6000003233000034634100064fa5000050f35000044b370000243a60000060e2100010a6360006c420700066c2600004a210100049f10000065f60400005d22300019a360000213a600004ef20700001d6030005da360000285604000443b600003e523100001831000054aa040004dd303000723a3000010a10100034ca2400033430300002571400038540100043a3710001e7e230002c9a060001b92060001b061300045da4000036375000077033000055510200023c2060001cbb300005aa10000064c303000035104000147a500003916040005b1206000255a6100037b604000185a030000fcf030001af2070002c960400030ae23000008310000284f5100076010000002d104000047260000542a030000053100001af2060000cca6000047b1000005c5b60000655273000046250000555f43000385f51000458b400002cdb400003263130002c7b4000004a203000385e2000041aa26000055a600004302270003923210004456040000251010004adb6000054ff4300002e2050001a6206000025b020003d936100025a2070004702230007331000000bc2050002bb34000014223100026826000026721400031c3520006c02500004ec3030004f7712000695a500000bd303000012625000003601000000207000423a3000001331000051a603000199b500002da3030003472050007a06040003854040004c3714000255b600001da2130000d031300030ae4100055cb600003bc3030002362600001d82210002741000004cca310001982300000d163600063e27200001d602000073b600004183700003a725100054f6240000605030004c123100013b10000070620300042ea400000cc660000733b500002fc2030002783500003eeb500000b660500046aa0500049fa6100010a3010006f22040001e7e4300009a3040004182370001a16030004a2a6100059d20300004bb600001076050006933620002512250003c4a300002c23010003b1b6000031735000072a2060003cc720000555f510005551050000061040002fe6300004a9221000311a04000199a20000022b600002632030002492310005a97140003486050000ac23100054ff5100030af130003eeb4000054f1050004a51010003787030000e430300042ea500002123300007a020600034ea6000030ae420004092270001d27050003c574100042eb500004a6b3000001a26000054ff2300038f7040002fda600001e7f400004cd20600006d323000166a30000377a6000043275000002a6040004a3a60000738a6000003c100000723a60000104b50000542a600000103200000843300003dba210002432600002e9330000060f13000022a600000b93300000b2703000284e100000b42310001e7e5100003e31000037a2700001a620300011330300000b2300007b3b02000385f2100073d2030003f03700003ef36000003931000073374000068822300066ca400006291000003ed37000000c2400002873040002de35100012ea500007536050001dde210000092700004c740300038550400070120500039f7030005073030006fc370000221b5000026fb400000fd70300052c340000555f04000140b60000140b400003c4b500003c7a6100077d60300046b6050000b2606000654b500001c5b5000034e605000125b500001cb640000060e050005b724000025c715000025a6100014a207000163b300000a5a500003de37100021ba6000010770500030020300077d6040003192210000d173100014b20700014a2060000be3300005551010004f7704000339402000339f430000a8b500003631000004311030000392130003acb4000054f101000211307000184604000458a4000037a3710004d46050002fe6160001f822100008d33000057423000076e60400013c20500010ca020004be70500005510000042ea6000035a3030000c672400041260600013ba600002fc30300039560400030a40300024d320000482b600002bf3510003fe6140004f76160004f7101000518a0600013022600026d30300066c10000077f705000221a400002872100004c7e240001046100007ac1000002056030001ddf4000004623000001632000050f3300002a23200007946040002b53030003ad1000005096050003bf3600003611000002b73630002b63410002122310005ed261000431f010005e7b3000034e604000762a0600038bb400002841000002af353000784100000080b210004c37050004c740200049f70500030af4300004130200030ae5200004db63000385f040001f4321000555f5400037b70400011a2060004963600003273030000eb7020002e020500010461400054ff540001112070003f91000000682310002c26050000846040006901000001be2250001112060002c92040001e7f2400006b250000339f5100062f370000284e200002fe61200039bb3100005e6360002c270600006530200050fb6000031162500077f7040002c120500003cb610004ee2200002bb10000029b3400000f56320003395020003463710005cc2730002feb5300047510000027a7140001ddf5400002a7060007283030000b57040000ad21000001e3300006837050003b421000039c3700003a72070000683300003a6206000339f02000093a6000021b60300039bb600001a9a4000004e3020003162310001eba500005f36050000976030003956050003fe1010004776040003a420700013c203000434b50000270321000474b4000012eb500007aa604000003a60000445a06000290341000060e030001b0a5000002a100000231370000284e410006c66060001dd50300050373600002e2060004f33030004f8b40000797e500004e4b400004c71050001cf30700012ea60000025b6100073c1000007206050000ad36000021e3210000712700000b21000003cca400000e42070006b8e050000562100005243040000c5a030005f360400042b71500022ea300005db6600003f13030005ea1000000f73230001d42030001b930300026fb500006933700004c7f430002183230001e7f51000326323000667b60000731b300002846230003bc2030002012410001b86040000d52060002b062600077f70600050220600039b634000339e400001c270500010c50000041aa6100000c23000029ba6000030af530000d520500027a6340007033500004f7716000613a600004a2b210001ce20400054110000001da030000b42300000092500006e1230000284e4200012e10000028731400010020500030a5010001b1a3100027231300036c20600005a6050002da20300058f10000002ba500000941000002746140003ddb400001ed203000166a600002db7200001f53210005f86050002d136000001970200017732100026130300002ba300005902720003042050001b0a6000064520300005e7340001f1b400004c3b310000243230002db7300002f1b600003c4b3000001d70600016a6140004d9a600000ff31300029b62500057a32000001c2010002153500002bb7400004b8606000012b60000458b3000074823000016a30300021a1000006cf2420005d0b50000034330000255b3000011fb4000036c20300005b2300007362700000b12060002d373000028d2040004b63030000a561200020ea500003854000003ba1020000172010003fea610001643040000b120500018360400014534000016f1000000b0a610007b03030005aa704000060f030004c31010001b8a6000000534000051aa500004c7f2300028722500016720600040b2260003b21030002c7a6000026d1000004f13700004d673600032aa500001b1b600004323500001b52050004fbf030000c2210000131330000347207000097604000080b400004e4b50000555e2300010a6140000fd10000049d60400003ca600004fd2500003f23300002c2b010003fea600000936600000042200002e93600002c2614000720100000398a6000017ab210005aab60000717b600004ad705000055b4000027a61600038b100000231305000330b5000052c3500004e73600001e7e1000045c2300000f733000004b70500004633000072da0300010033100006e33000002bb300004ccb600003e06040001b1a5100003a30200010ea500002e03730003f9a410002de321000616b600004df3700003f6a4100008a2230000d633000013bb600004c37360004b86040004c071600029b6360001a22050002efb400007a0a050000b2712000055b60000474a400000b5100000073b4000029d6050005f8a06000093603000509a050002ac614000311a06000784e500006831000003c76140003ed23600020e2030004613300005a9604000339f010000fce2300062ea050003eeb3000047be050004a2b5100000d3100002c7100000745205000284e52000377350000286230000797f500004c710100064fa60000377b300003851010003e0a600006fb27000001e23000035420300037d1020003e122600037c1030002acb010003b1b5000027b3700003d620500010f30300009770500010ce5300012a32300028510000030af500002fe71500050f3400004c7f030002211000005dd3700001b0704000563605000339f540007aeb6000046d3300001b62300004777040003663600001c631300065f6050003777500003622230003ddb500002bf3710004e5b3000053f2230000251000000ee70300027a612000284f2300022535100005e220000423b500002493400000942050003394040001433030004d9a5000067e7600000197150001c5b400000fce510000b0b5100027ab5300014660400047500000047400000044a10000010761400001d7040002b73730002b63610000946060001a16050000b56050005f820500001970600033950400066bb300001b810000005e6200000fb2230007ab20300020ea600001983500004a270400075e2070005e82060001c9350000580350000434b3000005763200005a702000596260000254b300002163400002153510003c82060003fe10000033e7120003b822600016a7050001df7040001e4a40000087a300003eeb6000016ab600002b3a3000039f7040000002050000c5602000184100000166a41000517e050001b1a2100002bb400003f5a610003c4b400003ab2160003491020004127060001b23700001a91000002db6040003712300003fea510000882020000876040000d233000004f2050002c9a0400030a6230000fd704000555e1300048b206000717a4000075032300004f20400045db6000034310300030af520004f77600003793040004da3700004a2b610000fce430003a42360005a03700002fe63400015b23000029e2030004953700004943600005dbb5000014320600071db400002371000002fe6130005c7a300000877040004c7e030005bae500002845010000256100004f87400002903610005d0a5100072a2050005426030002db1000003391010000fa3050000657020005bae30000044226000255a6000051126100044a0000001a170500029b74000048836000019a37000030a5020004126040001071000003272230005f36060006a43200001e7e210007a0204000385f01000254a500000863030004e410000010a7610002cb37000010cf2400026c2240007aaa500004db3400002bc1000006d2a050004420000004452060003623030005742040000fd705000555e0500049db4100054aa060001fc3230004b52050001637600001292050000fe75000073335000033ab0300029230200018320400038c6030000a420300066ba5000016a71300026a34000043620700070337000003120300014f35000004d32000004b360000463b6000067eb0400010c5010002b3b5000017d205000060e530002fe6140002ae20300039074000019c100000330a5000070120400036d2320003d423100079710000049810000001d612000385e04000272373000163a400007a7100000445a040001e7e24000390340000345a400004a6b6000036720600031420500025cb31000366216000065b030000fc50400044a73600004b1000001e62200000c123100038635000019d3030001032050001e4b60000166a2100010ea510005f8204000339f0300010020600051bb6000020122100010db500005b0230000166b5000067eb5000030a10300078fb5000027110000016c31300041337000038335000010cf5300025a2050000a432300054271400001f2070000c5b500005e8205000475b4100016a6050001ca3500002193700005781010001e63200002f2230000071260000022b20000183a060007a6b400000152260002973030000243300007ada15000130204000377a50000055b1000038c60500010bb600001b23050000152250005db6500003feb600000d3b4000026db030002436600004853240003854030001cd3500000fcf51000093b60000541500000792f02000163a600007b623000051f3710000512030001bdb5000032120300021b61500002737000005a6040004c7e530001ebb4000014f33000045020300062970400005b331000221a600000bc2030004a576000036370400044837000000022600034020500027a7150002dbb31000223350000000225000379230000060e2300062f36000019a3050003c7b5000003c602000084a6000003c6050003f4303000339a2100028d20700043936000056a2050007ad21500010ce5100002560300065e10000029db6000010a7150001401000004a57140003f5b600002ac6040001b06120001fc3030001e7621000385e510006ce3500000cb2050005e130300026d61000040432000027470500032d21700041ab60000723b400000463320002e62050005386150004c060600043e3040004121000001f722000027e20300010bb500000fce54000387231000025b10000091330000060e010001e7e54000797e0300011b2050003de3050003854050005dba400004a470500033f7050000b730300013b70400047030300032120500036531300010ce310003272030000273410000c5a310000b7206000163b60000147b600000b32050004756050003e00000006d11000002253710001d261600012010000011fa400007536040001eb61200066f20600072b37000041f3600000f73400004c12030001e74010001e7f4300054a204000097706000690760000398a500005b120700039f1000003112250000fce14000423a500005aa714000284f520001a520600010ea400001b92040000582230002b960500007b32000009cb4000027a63000033940300045eb400003cc00000071db300005d730300039f7600004347600007333600002f1a5000007b3300001e43600004e92070000a12040000a0204000107604000254b2100054220300053e20500053861400027a61300065f1000001ee2070000aa203000443a4000026fb300001ddf50000311a250000876020007522030002163700006c12030002db6150002153710002cf302000733b40000442605000503100000695a600002845020001af205000073b50000022a30000249330000060e43000627a5000039f36000073873000005910100006c21300070537000077a22600004e206000762a0400065e605000345a410001a6205000348a6000038510200016a6340001303210006113030005a1b4000033ea41000629b60000084b50000517e0300047ca5000037d1050000c0220000723a500000273310004c7e130004c710000029122100000020100053ab5000005423000023770500021b70400047ca60000117223000207b30000385f130000ff303000339e010002e6207000557b3000027a61000033c2310004f87600002cda210003cc7360005d93200004b52070006f0100000055a500004d4606000213704000060b020001e750100051c204000060f5200029b73000039f0000002b910000000120300009ca40000078205000443b300003f51000001b06020001e7f1000002561200009d3030003980000000b560600033a706000057b03000199a6000042032000076623600054b32100041e20500053810100011fb6000006d20400018360600016a70200037f10000010ce41000255b200003dbb500003f5b500000eb6040004fbe040006c66050001b0b5100052fa600000c13300000e13320000a3230000003201000073a41000362203000060504000274b6000025ca6100016a604000385000000243614000147b3000033950000049da6000049d10000046227300062d370000185634000345b2100001d70200002d1010004d96040003491050000fce2400018b2210000a51000001c26040001b0b600001b01000001b16050004c3715000311a510000281020004fbe0300036621200009ca6000024360400022ea40000385f530000f571400036330400034310500032822000030ae4300010ce230007aeb40000339100000517f050006c66040004ae2210000fcf020002af2070000412070000cc7050002f1a4000058f71200078fb300004452040003397500000182030001fd34000051b7040000fa220000339105000284f0300002bb5000056b73000015f3300003b635000031f20300030a40400030422600005321300008a20300051d30300001272000051b6150004a47210001ca37000029bb50000434a60000205a4000075030300065fb6100014b20600014a2050004f7b50000138a500003c923000012132000043620500073a2360002e4304000303370000339f130003ccb2100038572500013933000008072000049f7150007033600005c02030000b6b60000201372000363b0400004122500055550000005a7040003f33700007a7b600003cdb2100010cf310000ce2200001a11000005dbb3000013c20400010ce240003142060000fc62300033a70400035d6040001a9b30000438b600001113320000aa3030004b93300004ea2050000fb33000033f6120000061010000a3330000207a600004e73700005c7a5000034ca0500016f6160000e03030003851040000f56340002fd10000033940000013022500001db0100042f273000398b30000025705000146a500002c27140000fcf140001331000004f8b500000393030003430000004a6b500002e6226000151706000012b200000133300004df3400002e42260002042300001f037000072a22700031623000020e6130002376060007262370000e220300058f6150003f0340000271623000727b6000072a2260003d83700006d82300005d0b310007262360001a6303000797e0400029da60000792e40000274a61000054330000339000000226b400001d27060000483030003dba5000018576100030a1050001d534000011a2040003062030001e13500004ffb3000002e20300054ff0400002a7040003dda500004ffa60000339f420000b6a600003391040003ac7400001112050003f6a600000fea520004a3a3000008830200006a32100003a2400004f7b6000017e2310004c7e0500039f7140004cf3600002ab3300001da37000026d70400003f2340000e435200008e330000060e1400039bb410001446050001a52070004f47040004c37120004e9206000390b5000014b30300047a205000205a600000cc6130002fd705000717b4000039160600010c401000140a6000010b10000072710000066770400043276000001d6050006f723600060f3600000d3a300002fe6100000f56160002efa400000b93600006f72350000b4240000330b40000434360000166b6000008e2300001e7f540000fc4040002b3a500002642060001b8a5000010eb500002972030001076150003ac34000031100000051e7040002cda500002fe10100020ea51000285a5000070c6040004f6606000555f0300009470400010cf210003e321000071d3400000e4206000255b400001e740400050220700010ce5400020d2030001041000005ea6040002feb63000284e400001b020200017432100066ca600001ddf240000a634000034ca0300054a1000003dbb6000020ea03000284f100003f827300030ae400002844030003391020002673400002b124000038fa50000731b400001e7504000056370000482b300006ed2030000a5613000398a300002fe00000030a1020000257030001dd40400038332500045e10000016a71500050920500031420700009d35000009cb300000fce520001d270400039336000007122000036d2040000d52040000a5b300001ddf200003ccb500005a1b6000002571500010c4030001b1b510003122300001f7320000555e0400022c2600001dd504000147330000104b510004953400004943700006afa250004427150001b92070002e13210004756040006af6240002ba3030001e7e500001302130003e01000002c26130002c210100022b33100013d33000041e20700041ca600000257040000f56120000fcf2300049e2200000d16250005c7b40000474a600000b670400033a6050006cb22600030af100001643140001c26140003d527300037236000029d6030006cb2250001af2040007ac6050003f02310006d2605000345240000431f500002d3615000339f4100066bb6000002722000077f30600019e340000060e2400019d3400007982700000fe7600004fbf0400075f3030006b8e030000b120400066710000051aa400001a620700045db500001b16040000976060005dba500006c0a400000fb23100045ea500004d971400005771400028440400028f3030006b85000003c32720004f7360000097602000243b600004963700000b67030001a9b4000067e3500003c322000030a10100028ca4000018e36000043530300039075000021fa3000002ba100002c26350005ca2060006ab237000185361000003b500000993030001b061400046e3700007112030003903500000d3b300006ab23600010cf510001dd1030002052600000e13030001077300003a9320000073b3000009b3030004f834000010ab310000d3b6000034f3700006742030002fd604000060e510004f87500003863600002cb3030004a3a4000010c5030001387400002c20000003a725200045db40000771b40000398a40000254a3000033c3250000ccb210000112300001c9210000185b410000fcf5400047bf03000311b61000385e230003a822300010933000024132100034c6050000783030003c71000007a0606000443a300004e5b4000005a60600033f60500028ca500006c01000000fc50100048b22600070c1000000b0b2100016937000020e7120007456060003dbb300000c66160005ba5000001c2a61000438b400006072320004f8100000084b3000023220600025510000030af230000543500000533400005baf400001e750000005e6300000b560400044ab600000576340003f336000031324000014f340000060f140001fd330000717a5000044a604000330a3000028410500020c221000060e520000b56160004ffb500006802370000d163400068220300010770600034564000060f37000004834000068023600010bb40000027330000140a4000010470400002a60500078a3030004392030000992130003e53700003a72320000273400002012060002e237300029d000000701100000080730000541e0400001122000003d2300004321000000d17300000b72030003956060005403030000fe742000474b3000007723000016fa400003d83600002b97360004393700003792230007af3700004be7600004f660500065a23600041b60400024433000031f37000026fa30000146a6000065e606000065b6000065a235000541f0400014b20500014a2040003a13030001ee20500013634000027a6140001851010006d160600001b1010006fc3050000323600003e0715000285b6100016ab0300023c22500002f3400002b920500048b20700027a10100013c20600078fb400001bda5000034eb600003cdb60000423a600001dde5000002a7050001b8b3000035927300027ab6300027a21000012a37000005761000056a2070003ddb3000013022700050e3200004f8b600000273210007536060004f7100000339e530000604040005973200005db26000027a00000028410200004f20300009420600041f3700006c0a600005c7a60000741203000502271000147b40000284f4300054db400002f737000021fa410004323600002db70400022321500033f604000629b5000012a203000146100000557b400000642200004bfa5000001d61400029922000016432100000b3430000b935000020eb500001836050000442250001263300004cd2070002ed37200011a20700043f30300014b332000385e4300024c2020001b1705000060f54000179330000237704000060e020002cdb30000140b5000010db600001112030000113500003de3700000fb37000021223000008463400045e7120002773210001172030005175000000a637000054a2060003d332100001263400031d203000498b600000eb70500009b2030001e74030002c1225000057612000060f230001e7f5000009d34000025c000000001340000330b600002de35000053e2070002f1a30000057b630000847300005a96060004ad1000002c43410001b1a600002841010001ca3030003823700003813700001a9a6100005e60600006c3030002b720400061a2360001bdb400001f110000007222300010cf540001e7100000546321000013230000080b20000221a500002f1a6000024037000044a7140005d0b600004fbe0500037235000007733000078fb600000992030002f1b40000243b2100010c4040000e420500046b604000551b60000458b600001e74000001b120500014c1030000fcf520006d1604000431e04000474a5000005e6310001c033000021a60400053a10000011fb500006141000000b923000010c50400005a6140000f56350001e7e200003162730001a9a4100076e6050002ac10000005ea210002ef100000517f3100073c6050005e0a150000f561300026fb6000041c6050000256140000fcb0200010eb400000d52070000152210005e0a140000eb61500017322100030b2710001dd100000609236000423b3000010cf5000023c2070001a02260002763600003dda300005e7b500003cd3600001dde530000fc5020002ad3210003252040003883030001e32250000f5b030006933050005342320001eb360000022a400001df6030000d1b500005c7b500002557360006b8f04000254b500003c7b600000a5b400004fd2210004be70400053423000013123000044a60500034f3400007626050004f8360000339e230003cca410005962210005036060004b8605000753603000207a3000010d1000001a1a030000605010000cc70400047c1000001e036000037e23000034b37000066ba600000533030001dd4050002f727300018a20600000022100035da500004b7b4000043150000058f70500022332000013876000021fb60000351203000185a420001bda600000cc604000226000000723a400005e62360005f82060001e83400002a222000020e604000025615000183a040005e62350000a8a4000021b6140001832050003b63600000f56150005e02150007823030001bd100000792f50000104a510007362600003f42030001e7e030000b12070002b52030000c03200001762070000d3a600005e82070005e02140001121020006002200000b0a2100029336000001db61000055a4000051aa600002d310000044635000010c1010003487150001e476000017d2060005252200004126050006882600002e32710003eea4000027a2140004e920500003361400013b70300005434000005337000010610300016c2060001e910100074560400039bb40000104a600000cf3030002df2730003033210000657120002377130002da27300037ba5000003370200027aa140004ffb6000033f73500003223000022160300010ba600000fc1040005bae400001c321500013863400024836000009c1000003633600004e5b600000eba610000412050003293700000923600003b1b400005b120500050360500010ab6100026d6040001c5a600001046040005ea60600039fb500003c4a400000722030002070000001dd1020001b923200024032100011fb300000bd203000509a0600026fa600000a56140000fe76200056bb420001cba6000077a2060004f6a0500031f360000060f01000019614000087a5000005130300016fa50000033a60000255b41000254b31000254a60000695b400002c96050002383600005a822600001276000051eb500003637600006987600002bbb600005a8225000377b400000323700000a5b6000018460300020d30300023136200002f3700000682320000d410300044510000015b33000066ba300000b27060000fcf040000172030005e07140000fcf50000071230000057716000557b500004c7f0400009460400003c2020002a827200002571300079210000069722000002ba200004ea2300005982370001df6050005171010005992360002f73600004d330300002123000076220500027a71600076ea60000104a6100005a705000771b50000194236000283220000191215000163b400001ddf1000067eb600001dde400000a8a600004af34000037b60300013830200026a32100018a23500039ba4000009e20300046c3030002ed3620002b9a05000284e530007946060001ddf410000b27050001dd10400070d2040002dba600005852260005842360007626040001a520500029a2730001b870400021436000029722300011b206000458a3000021fb61000585225000104712000255b6100011020700010f2070000196030005a5370000771b3000038323200008461400052f6040007a01000000113400005bae410006d2a0400063730500059e206000776303000226b4100009d223000474a300002bbb50000738b40000541e050001012050002efa61000163b10000377a3000021833100058f706000339f40000185a4100001d6060000fd60500054d76000004f2060001c5b6000028927200028827300003c7040001e471600067e7040007a0a060004b7b600000013700001fc36000041c60400006050000071db50000060624000443b5000006d2030001593300001dd7250004cb2320006893400005db250000339e50000165220000205b210000443210002cdb6000005763500015d214000738a400000442270000d3b500004a6a5000044560600061610000056a2260005096060000eb100000733340000738a5000005761300072060600012e60400017e2030001466020004a47040003acb500000792200000947060002b73230003c4a60000033b500000e020300006b240000792f400000e020500003f3030001dd10100052fa500001b0b61000060502000558237000097100000147a60000345a510003a3303000207b2100030af300000da2070005582360004a41000002cb251000025702000554226000390b300000723010001bdb600002bb36000048a34000047bf410003907600005542250002b7313000094a050001446060002f1b500001a02200004ff6300002ad3710002b820300034c2050005bae310003903600000fce0400066bb4000009cb50000284f200004a2a600000d1a5100030b2060001c57160002632230000fc4030003d93100000fd71200037bb2100013123100038637000025833000054fe050001a1000000760605000613603000057615000498b500005ca207000438a3000068370600025f27200003c70300012eb60000714206000551100000701a06000361b6000019900000033c2070005a9100000390a5000033a6150003c466000067e3600001ddf430003dda600001d93310005e071600037ba6000026c20500072623100010ce210000b4207000431f0300005231000011b302000293350000423a40000060104000513a1600049f7040003312060004463700004f4100000784f0300016f61400026fa500001f1b60000015227000513a1500052c2160004a922000026d7050000591020006837040002b730300012510000004931000063e2200004be3600004fbf010004c230300048a32000052c21500023c20500010c40200016a6150003272070000a420600001d6150000092300002b070400006576200052f10000011fa6000039560300050f7600004436300005c9b500002c270500023a23000077a207000542a500007a6b300001ddf300000002270004f83500005d93400002e23230005c4a0400005b33000012a30300057b303000185b510001a160400016a10000012e7040004c06050000942040004cd20500030ae300001ec3730002fda310004a2b500001660000000931000001672070000a5a40000731b500000e420300059f6340005132160004c07060001516140001ac3700004757040005132150005bae2100023770600004e2050005022050003c4260000205660000012730000627603000207b500001ebb500001406120000862060001bdb210000cc60500067f203000541e23000698100000151000000613a50000475a60000035101000068230000112105000084a5100076220600008710000047760500013d1010000ee70400010c10500029d60400021a6060000eeb50000080a4300039f71300064f6040000fd7060000d22200004a36600001cd37200002d102000151100000106105000087a6000019423200021c2210005baf0200018f36000049db600000f91010000a810000001da6100013800000049122000072d76100030b205000044303000717a600004f47050000ebb3000067e3040000fc105000733b600005baf4300047b10100005e705000339f530003c82610005e0a420006f93700002ab37300010eb200004d66160006d2a060005a1b30000125a500005551000000fcf4300062f3500001c037300039f10100017337100000f2100001a1b420005a9605000654b60000717b5000039fb600002b9606000434b6100000b31000000a3100000b92360004d67150005ba5020001b0a020004e476000005e20600066ca500002d620700045c2310002d520600038130300013360600054f10000003cb60000383304000517e510004222060004ea237000163a5000039073000001b31000000e205000138b02000104b6100013360400051371500012d22100010e0000000f5614000541e5300005ea0600010d00000002530200068e3700002cc20600039033000044933000055c1000000f223000010a0000004e02260004d671400045c23200013871600000610200010700000010600000046ab010000d41050000c560300013371600019420500004e2070002d26040001ac3230005baa3100010cf4300010c1040000fcf010002c42270000f51010003863400004ffa400000fe0000000013030004db22600044560500001960600010ce040006ab23100058fb0300010cf020000f5b630001dd50000001232000034e1000005c7b600001ed223000614705000104101000345b60000498b400000ac2300000fc10000051b7050001543600001ad2230003042060000fce030000d623000010f22300004b7600000a8b6000020933000017e20400017d2250000f50000002d21000000fc10200000b3300001e227200037025000000a30300035d2600006d22050003c4b6000005a10000016a7140002ac615000199b400000323100005baf01000185a51000199a500004fbe51000185a610000eb0000004d9100000084a610001712050002ae2050001dc272000019601000198330000199b3000021a60500006040300009c3300003b17400002a92060006c42060005c7a40000139370000207b6000047bf050004f610000001970500001da310000b26050003911000003fe704000701a0500069a22000022d2300004fbf0200009833000071420700015170400067020300069d36000027637000033a6140000fb230000517e4100014a223000164225000482a500006c06500003f56140002267250001793730000fd7160003feb6300002820500070c60600002bb600000d40000003ccb400002802100005bae520002ac60500010cf030000a8b4000010c10300000720200012436000001d7140000c83700004aa2150000c661400035d6600000a030300021fb300006183030004272310004bf603000084704000339f500000d4104000695b300005e7b600004aa21400049d630000423b4000035f2400003395050003b1a40000022b100000923030002153700002bb76000078e205000646340000431e5000055c720000695b500003e0605000025a600000fc1010000eb7360002ac705000320321000541e130001c1272000060e540000b5612000284e0300001131000055170400020922000066c6600000c50000005aab500003b1340000517e2300079750000028b20700010a3610001ebb300000d532300074510000006422600013a20300025b3500002b92060007a06050001bc26100018b204000062235000022b400001f1a400000aa32300048b2050006903600000d3a40000314221000717a30000166b5100023a33000015c3730000b600000006040500005a7030004fbe410000ab10100000131000041b1000005c62060003b921300013f3030005323030002ee2030000a5b6100013870200027e206000254a4100038f6040006f630300010cf4100010f20300039b10000013b6030002483700000372300004da32300007410100026fa4000054db300001477300000be2300001453720005dba30000541f250001ec363000717b300001dde30000339e420000ea3600001493500004ffb40000438a500002b12300004032310000fcf2400010aa6100047c60400044323000022b3300005f810000009810100033527000028732100026d614000771b600000e33600001182060001172050005c41000004d9b5000060e3230000970000005c7b300000eb7040003c820700054ff0300054150100002133000003f20100023837000018b270000330a400000b67160004463600001932710001dd40000018c3300001082040002632060000b271600072770400012932300010a6150001f32030007a0a040001183320000053230000862030006d260400041c7040001cd3620005c4a05000000206000065a4000060f35000000a313000084000000654b3000021b604000509a040004ffa30000738b300003916050000f521400059f614000060f43000284e5000075e206000080000000100325000463a60000118203000226a510004a120300051b1000002ac7150001b8b600001eb760000391614000312240000613604000167205000434b600007aa1000004f62050001eba600000f5a14000517f54000445a050002bb3500001942060005091000004fbe210000730000000e72040005c97040001c937000014a2030001c03230004ef206000395b210004a4b600005123070005bae32000084b210000e12050002b07060000a8a500007ae1000000576140002143700001672710003002600004a73030001cba610001922210000b26040001cba400007aeb5000017e20600017d2210005d93120000f6323000432b04000745a050007192050005a1a400007a0205000025b6000005710100046310000006500000055b24000017e2320004d46120002376160005092060005d0b4000038ca210002efb5000010ce0300001d20300017120600075c2700000cc70300005e00000016fb6000029422100005a000000125b600005d01000001b92030000351050006092310001ac3730000570000004c37040000601020004fbf050004fbf540001fc37000002610100035d6120003c5b410002ac612000385f0300045da600005dd360000060f530000fd6030000b571400002d10500054f5000004e5b50000013223000513a520000d93730003a72300000d1a60000164226000517f2300041aa250004302260003cb20300054aa0500029a2030002df26000004d00000041a62400004b0000001302140004302250001a9b500000bc206000614b60000284f40000033704000654b40000431f0400054fe030001773700001d13400001b1a610000cc2600000ac3300002d26050004fb5020001b1a050004327040000f571600010923000051a71200003020300025a206000385e030005e6232000452350000522221000541e4100042eb4000049da500004ad61400000e2060005bae430000aa2040004311000000b932500012b2720000c5a5000034eb610005f43030000fce5300016a70400003c0000001a1735000185b6100036d20300071db60000285a6000011e22100030a500000517f04000627a600005c4a060002b72030005ca205000453223000084b3100017936300049fb600000c5b510001c5b3000000610000047be51000003a30000025613000438a4000026d7140002bd2620000601010005c460500020b20500054db60000477a600004182360002442240002973050005953130001e123100036b21000030a10000002d000000470203000784e0300000610500002b00000002a000000117303000087b41000794605000185a0500049630500034560300032630300011c2300002022210002b3b3000033a6060000250000005a03600000493030001337050006c610000040922600001db3100002200000008a20400038bb50000080b310003173600000fb2730002dbb600006b8f050005a732300045da500007a6b5000001d0000000b270400047be240004a2b60000479303000431e2100011820700011720600050fa3000042ea30000541f0500000433000057b31300041b6500004a32600000190000000ef27200001d101000518a210005a82240000b61000004e4b600001be3700005483600004f320300033c230000060f2400006b2300004083400001082050002e233000021371400008e373000065b020003481000001752300001bda4100001200000005c20300020a2030002483030001453620001dd62100078e2060007337500005302030004ff2300007383300005a1b50000695a300005f276000000600000005eb41000183a050005992350000833710002b9a0600000300000058f7040000f52150005982360004573210003e3216
  | 7 => 0x6e31000018e5000001cf2500001ee5100002676000000ce30000024b21000020f0300001ff43000002f2000001bf64000014a05000020e5400001fe5200001de43000029e03000014603000014a0400002970300001af6400002fb30000019f4300002340000002c603000009a6000001ee64000000f3100001af10000005e13000001e61000001703000004e42000017e2300001de5100000ef6000001940000001ce24000022401000007f5000001420500002140400000ba04000030b6000000ae03000014204000016e0200001be6300001da5000001ef06000018e4000001ef4100001ee6500001ae6300002040300001f40300001df13000022400000019f52000001260000021f6400001de5400001ce54000021400000008606000007f2000001db60000003e5300001be43000014f0400002b710000005721000018e6300001ae43000020f5300001ff53000020e6400001fe62000009a50000017e53000002e31000021703000015e5100002040000001f40400001f400000016e5200002910100000fe40000014e51000030e6000001e40100000ae0500000e70300001af3000000a705000017e64000022f0300001d403000007f30000001e21000018e2000000ff50000017623000028101000016e6400001ef6100001ee2500002bb6000001df53000002a6100001de6400000b400000030e50000013e4000001ce14000000f1000001e404000015e4100001ef53000012e53000011e4100000db3000001be03000026f04000010e2100000af64000018f54000008f0600001d50000001df42000024704000017e13000014e4100001ae1300002a100000009f1400002e50000001ce6500000a40000000ca50000016e32000009a3000001850200000761400001be54000026750000009f62000026e50000014f0600000560400001ae5400002a604000014e63000002e20000009400000003100000017f25000029f5000002db6000002fe50000013e30000002a3000001e40000000fe41000030f50000021f0500001cf5400000510000001ce61000018f6300000ef03000012e2300001a61200001df63000016f0500001bf4300002af03000002f4000000eb50000010e5100002710100001be5000001750100001d40000001af43000024e0500001ae51000021e03000015e2100000a70300001650300000460400000ae06000019e30000028e5000002ff40000002a31000017e03000012e61000014e21000011e5300000ee53000019e42000010e64000017f64000018e62000008703000010621000008f15000007f64000016f6400000fe31000015f5400001c40400000971400002510100001b40300000be03000008f23000007f12000019e43000014f54000001a21000013e10000018e3200001550200001a40300002161400000850100000750600001cf64000012e43000006f51000011e2100001ce21000005b2100000370300002fb60000017e61000030f3000002be3000001da61000010e3100001450200001bf53000007e6000001be6000000640000000b70400000ee23000010f60000024f03000005f5100001af5300000cb30000016e6300001ae6100001c40500001cf13000004f64000010a2100000771400002e350000013f4300000ef5000002be10000027a4100001b40400001bf02000017e4100001ce05000014a41000005f63000012f5200001ab51000014f63000007710000004f0200001a40400001af12000010f25000025621000005505000016e4300000ee6400001350100002df50000022e0500000450600002550000000fe2100001ae40000012504000011502000005a60000010503000000e10000030100000003f15000026e04000022101000007613000017603000019e5300001ae6000001cf2400002f50000001ce0400000470400000de61000027f40000018e4200001c50500001bf63000003f23000003606000002f53000009f50000014e62000000f30000028a60000012f61000011f5300001ee05000025a2100000ff43000008400000007e16000007400000002b10000010f64000019402000019f3100001b50400001af6300000df3000000ee1300000350100002870300002d100000024500000015e32000022500000025a4000001a710000002f61000005f0400001a504000005f5000000810100000650500000cb50000021b60000018e5300000f502000014a21000014e32000002505000005f60000017e51000003725000001f52000009a2000000460300000ef52000012e64000011e5200002db40000005e03000016e53000005e65000005506000010e63000001f6100001db61000018f3200000de51000019f30000004e06000004500000018e5400001e101000017e2400001fe03000001505000005105000013e2100000e50100001d710000019502000004106000029e60000012e14000011e32000021f04000016e04000010e4300001de3000000de2400002ee03000003715000001500000017f4100000ef64000017e2500002260400000ce5100001ab3000000540000000fe52000003e21000003502000015e42000006f40000004e54000011f20000016f43000004400000016e05000003101000014e42000018402000002e6500000250600002160400002df3000001fa50000009b4000001d613000015e5300000210500000ce5000000de3100001ea21000018f52000018e6400000ee61000014e53000002f60000003e6500001c400000008f05000003402000013e31000017f10000001e65000001506000000f4200000ce4100001bf60000018403000018f40000015f32000028500000001b40000012e24000015e5400001a613000002e43000028b6000001762400000ee4100001af6100001b400000010e5300000110500000df65000002406000026b50000016403000012f0300002ba40000014f32000002b61000014e5400001a500000017f21000017e65000014a03000013e42000000504000027e5000001a40000002610000000ce6200000d503000012e51000011e43000016f03000025e50000016e6500002ae06000010e24000003400000003603000017404000017f53000027b60000001e42000003a2100002af05000001a40000001406000027100000024f05000012623000003704000013f2100001f500000018f62000002f65000016404000016f52000024e03000013e4300000fe3200001420300000df24000019f53000012f14000011f32000018503000015402000012e5200001aa5100002af04000010f4300001940300002bf50000010e25000027f5000000240000002c60400002eb6000001440200000ce31000019503000008e0500001da51000015f52000007615000002a40000024e04000017760000003f06000001f65000017f6100001ee0400000ee21000014f52000014e6400001750400000cf3000000de23000015403000015f41000017f40000016f63000001501000012606000003e0400000cf5400000e60100001d713000000e5400000050500001650400000fe43000012e06000014403000014f4100001772100001240400001140200000ee54000009e6000001040300000010400001ca2100000de4300000c503000013f4100002565000000460500001ee03000000f50000012f54000011f42000001400000012e6200001aa61000010f23000010e6500002ef0400000ef4100000ca41000014f0500000ee52000001602000013f3000000771300000cf62000000e32000012b52000012401000012f2300001140300000040500001a71200001550300001c605000017500000010404000010f51000014f6200001aa4000000f40200002e360000014503000001621000003626000010605000011e3000002636000000cf5000001aa6000002ce06000009e50000010703000010e0500001e50000000ff4200002ae0300000fe53000011e5000001de1000002bb4000001736000000ce63000028f40000010f03000004703000000f54000018f6400001c60400000af0500001ea0500000e40100000f50000000ff31000012f64000011f5200000de53000018404000010f63000017b4000000be2300000040000001450000001250100001150300001af50000006e5000001850400002cf0300001050400000ce2300000ef5100002bf3000000ee6200000ae61000026f6000000a60400000de64000017f6500000ea60000002b30000009e1200000372400000d33000000e40400000ef23000017405000014a06000008e06000001101000016f6500001410000001750500000ff5200002bf2000001640500000df4300000370500000f40000000de65000015e4000001810200002ff50000021705000025f6000001650500000be53000017100000009e3000001df30000006e4000001420600000ae51000022e0300000da50000001a6000000b70500000ef6100000b606000009e5200002be6000000be61000007715000012f0500000e50400001710100000ce43000015404000014f6400000af03000030f4000000ae24000015f30000007a5000000da3000001610300001550400000d403000014404000009e64000008e13000007e6200001462100001450400000ce52000026704000015e1000000ee6000002aa0300000961200000db6000000df6300000de2500000be4300000470500002a62100001ae10000001f03000012624000012f6200001ab61000005b2000000cf2300002635000000ae3100000d40400000df5100001e60500000ce54000010f6500000cb60000007b40000005a5000000bf04000012402000015102000011500000005e53000009b60000002a60000009e3200000af06000006e20000010405000004e62000012502000011400000019e2000001af4000000ea5000000bf2500002fe40000014102000010505000008e63000007e52000007a2000000166000002c605000009b2000001260400000af65000006e4100002260500000b50400002e70300002b610000017a41000012e04000009f1500000160300000ff53000017e40000008e25000007e1400001840000000df2300000a503000003e1300001310100000f403000005e0400000c40300001ef0400000d504000009503000006e5300001210400001110200000bf6100000f503000005e2300001da30000010103000005500000004e52000008f03000002e5100000570300000d36000000cf5300000ce6400000af24000002b5000000e62100002470300002210000000ef6200001740300002be20000009f6400000e402000005e61000008e43000007e3200000870400000d73000000cf2000000cf41000004e0400001640200000e502000009f10000001a50000001e51000003500000006e2100000be6400001f60300000a100000003e6300002de3000000f10200000ee5000002510000002be5000000ae2300001740000000fe20000002e41000002e30000008f16000007f65000009e2000000be14000009e6300002fe30000016e03000021704000005e43000003e2500000971500000de50000001b50000004e3200000d100000029b5000000850400000750300000cf6300000ae4300001540100000e101000016400000017f50000002e6300002410000000c502000010f04000009e43000002a50000006502000017a40000010205000014401000001e4100000b10000000de30000005f52000010a05000008f25000007f14000004f65000003e43000015e52000006f53000007f1000000c10000001cf0500000df60000005504000001e62000003f0300000450300001ab50000027b40000014a42000001601000014e52000009710000015405000002e2100000df25000005e60000001b60000011f4000001240300001140100000d40500002de4000001ff50000010401000009f4000001440500000be54000015e30000008e24000007e1300000d505000003f16000002a51000005f6100002ae05000004f0400000b604000006e10000006e5200000ae53000002f54000013e41000001e31000003504000009b3000001e604000009e5300000be21000008e54000007e43000012e54000011e4200001f100000010e23000003601000002502000006e32000017b2100000f40100001240500001140400000ae64000028e03000014106000005e64000010402000017b50000003f25000017e50000008100000017e60000007a40000004e0300000d103000009e1400001df5000002cf06000001f5400000bf14000003e0600002ee6000000be25000014400000002a41000000e2000002162500001e603000002f6300000761000000af43000025f40000010604000005e1400000d76000002e10000000150300000ae65000015f50000004e4300000fe42000002f1000000e403000009f4300000cf64000013105000009e15000010e0400001c500000000e52000019f4000001210600000c40400001110500002ba3000000f404000003e24000006f30000013f1000000860300001010600000cf6000000c504000001f62000012f43000011f21000029f60000010f31000002e62000008e64000007e5300000b404000025a50000002a1000000ea2100000ee5100001260300002ef50000003e5400001e100000030f6000001a610000007b60000006e4200000b621000012e0300002470500001210000000db4000000a40300000e405000012b62000024603000000100000002a21000002e3200000bf2400001250000001e20500001af2000000be65000008e15000007e6400000940300001200000002150000001100000000f10500001ab4000000d500000001e6300001000000001010000002ff3000001240000000c10300001210200000961400000af6300001df20000011f3000000ae25000010f5400000ff2100001010500000b40100000bf53000005e24000010400000010500000009f13000004e53000017a50000009e6500000860400001de60000008f54000007f4300002fb40000000f43000008e16000007e65000001e2300000a40400000af5100001d61000001ce03000006f3200000e106000009404000009f52000009615000005e5100002db50000000501000014b62000004e6400002c50000000f000000030b5000000ef1300000df1000001db3000001210100000f10300000a621000003e6400000ff41000027b5000000c623000027f0300000bf64000005f14000010a6000002525000000b501000005e52000000f52000004f43000002e42000004e6500003040000000af23000028100000008404000007403000010e60000002710000027e0300000e000000003e1500000a504000009f6300000de6300000ef2400000640200000e10200000950400000ef53000003e03000002e53000008f14000007f6300000d406000008e26000007e15000017f60000019f20000030e40000001e4300000ae04000003f0400000ff20000003f54000010b31000000e5100000971300002ce03000003e16000006e54000001f40000012203000008405000007404000008f63000007f5200002950000000bf0600001ae50000005404000028f50000002f32000004403000012a03000030b30000002e5400002fe51000015e20000006403000006f41000001e5200001ce0600001fe04000019f10000000e2100000c50000002f10000000e104000022603000005f54000026f03000005e6200000cf10000004f63000007612000004e0500001e62100000bf0500001df4000000be06000001e4000002ee63000002e4000000df31000001f2300000de60000005f10000005f23000003605000001e54000003404000004404000004f52000008f24000007f13000029f4000002a60600000db50000019e5000000850500000750400000e400000007a30000006f5200000ce5300000240200001270600002f40000002db30000003f1400000650300001ee06000003e26000026b60000012f06000029f0300000df4000000c405000025e0300000460200000ca6000002de5100001e704000002f5200000df5400000d105000002e6400000bf65000002b20000003405000003f6300000361600000df61000005f64000026e60000017b6000002ee5300000b405000004f03000001403000000e3100000550100001fe6000000af2500000240300000b505000002f4100000450400000a405000009f6500002bb5000002ce23000003623000001f5300000a505000009405000001e6400002e40000000c10600002bf60000000e42000009505000009f6000000d10400002be5200002df6000000cf31000009a40000003f2400002de41000001402000001f41000014e06000003505000028b4000001220400003050000002ff60000009f2000000b104000000f21000002f62000025e60000000e43000030e30000012a0400000250300002ae63000007e5000002de6300000a10300000b60500002ce1300000df5300000c00000001de4000001c10000000910300001460600000cf4200000c10400001ae30000022e60000015f4000002a500000000e3000002cf0400000cf51000001f63000024f6000002be42000002f30000001502000008f26000007f1500002e75000002ce65000003f05000019e10000029e6300000840600000740500002a60300001ab20000015f10000006f5400002ae0400000040100002d400000007f40000008506000007505000011f1000000640400002ae5300002be6300000a500000006504000006f50000028e53000007b5000000c102000007e2000002ee50000000f41000019e40000000e5300000bf03000005f6200002ce43000004f0500002ae2100002c606000006f10000005f20000000402000002b41000025f0300002ee04000004405000005e50000007b20000005502000015f20000029e5300000810400000710300000450500002be1200001c60300000df5000001de2000000b50000000cf4300002bb30000006102000002a20000028e4000002c400000001e6000001db5000001070500002de50000028e43000003f2600000d40000000de40000029e2400002e70400002ae43000024e6000000340600000b403000002b4000002bf54000010f05000000f51000002f64000003506000008f0400002bb20000005104000007b3000002d50000000050200001ef05000017f0300000a401000002404000004103000027e53000028e6200000ba2100002b40000000af0400001af60000002504000009402000002e6000000be0400002af65000005f0300000a60300000be24000029e1300001cf06000001f64000026e2300001aa50000000f2000000ff4000001ae2000000b20400002a50400002df4000002ba6000000b40200000140400000ae63000011e4000000870600000310400002a20300000150400002bf10000009e13000028e13000009f30000027e4000000a406000025e53000029f6500000210200001c606000027e23000024e23000021e6000002a400000026e0300000950000001db2000000ce6100000ce60000029501000024f04000028f5400001da60000002f5000000b10600000a605000001e03000026e53000021f03000027e6400000e60300000110300000840300000740200000bf4300000e604000007712000028501000029f24000006401000009106000029e4000001770300000cb4000000af3100001c621000025e43000026e61000023e52000024e1300001060300001de50000015e50000009f3200001ff0300001ff6000000ff10000028f6200002fb50000010e03000027e13000008e14000007e6300000b000000022e23000028e60000021100000021e63000005403000000f5300000fe5000000bf51000001e5000001df6000000b105000009e10000025e62000009613000004402000024e65000028f0300000bf23000008f10000007406000029400000006f20000017b0300000470200000e70400000040300001cf04000020e5200001fe5100000af54000012f0400000a105000000503000006500000026e43000000e50000002e5000000af61000008500000007e4000002ef60000027f52000009f54000009105000007a6000000c400000023e42000009f12000028e61000012605000005e54000004e63000001f5000002ba2000000ee03000012e05000001100000027501000003403000025e13000024e4300000540500000b101000026f25000022e5300000ee04000021e13000004406000007616000007101000028400000023e6300000250000002be4000000a606000022f0500001ee6300000010100000a104000006105000008f43000007f32000008e03000025f5000001aa30000005704000026504000005b50000027f64000020e4200001fe2100002ba5000001de52000009104000011e20000006f2100001db40000025f54000022e6400000ca61000029e50000003e14000021e25000024f21000005b60000007e1000000bf54000014e04000000f40000030b40000007f60000003401000001401000002e52000026f61000005106000009610000025501000005603000020e6000001fe6400002ce04000024504000004606000004100000001f60000023e0200000af5300000ef04000005f43000002405000008f65000007f54000008106000007105000009f53000027e61000006000000004f32000008f13000007f6200000b60300001f60400001730300000ca3000002e76000001ee53000006f4300001e606000006104000022e13000014604000025f62000021e43000009712000024f6500001de4200000d624000002b60000012205000001e53000008e0400000ff30000023f54000027e41000026e64000012a05000003621000003102000020e3200001fe31000022f04000001405000005000000025e4000001ef0300002a60500001ee24000028f60000003602000005f21000005102000023500000003f4300001de61000022f25000004f54000005f53000002106000004105000021f61000008105000007104000004f62000026e14000000e40000025e61000024e64000002f2100000610300000e100000022501000003614000020f5400001ff52000021504000024721000009b50000023f6300001cf03000027e60000021e05000002e10000003000000027703000025e2100001ee13000001106000024e5400002050300001f503000008f64000007f53000003f6500000310600001de3200000be63000005101000022f6400001fa60000029b60000003f13000021f2500001ab60000001f31000000500000004104000006f4200002fe6000001ce63000011f50000002f4300000210400002760300001fa2100000ae2100001da40000002f5100001be52000027400000020f6000001ff64000023e6000001ef65000009e6200001aa2000001ae52000021f6000001df54000011e1000000870500002bf40000005f24000003706000001000000000e4100001e501000004f53000022e61000026e54000021e24000003105000023e30000001f4200000110400001d503000026703000001f51000000404000003604000026f50000002103000027f60000027623000020e6300001fe63000019f5000001ce1300000e500000022e4100002750000001ef24000021e54000026400000025e4100000fe3000002560300000cf4000002650000001be02000019e41000024e1400001df6100001ae12000003f64000009e40000020e0300001fe4300001df10000007e3000000d62300000be0500001ce2500000be13000001102000012206000022e04000003713000025e52000002f42000024e25000022a6000000010500001be64000012a0600002de6000001da20000008e23000007e1200000ae4100001ae6400001ee21000002b2100002cf05000024613000021e0400000860500001de63000009e42000006e51000025400000024f54000023e40000014e05000019e3100002440000002af06000002610000001f4300001ee4100001ce43000028b5000001fe5000002ef0300001de1300002aa2100001be32000022e51000000000000021e14000025a60000005e63000023e5300001ae32000004e02000000f32000000103000019e5200002910000000eb6000000aa21000002b51000003e0500000fe10000014605000020e4300001fe2300002c10000001cf61000022e2400001ff04000021e6500002eb5000001bf50000006e30000023f30000024b60000023e5400001af5100001c504000014e03000020e5000001fe54000024625000003e2300001b50300000ce40000022f6000002b612000022f41000008e53000007e42000021f54000022e2500001a503000000102000021e6100002ce05000029b4000001f621000002e61000014f03
  | 8 => 0xe40000000e30000000e52000000e10000000f43000000501000000f52000000e51000000e21000000e31000000e42000000f21000000e43000000401000000f41000000e53000000402000000f30000000f51000000502000000f53000000403000000503000000101000000400000000e41000000404000000105000000f10000000000000000f32000000103000000f40000000102000000f31000000e50000000e20000000f42000000f50000000504000000e54000000505000000104000000e32000000405000000f54000000500000000f20000000100
  | _ => 0
def Z_I (s : ℕ) := bar 254 (Sgen 254 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_2_0 : span (Z_I 2) 1 0 = true := by decide +kernel
theorem z_2 : span (Z_I 2) 1 0 = true := h_2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 4 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 4 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 68 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 68 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_300 : span (Z_I 5) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_450 : span (Z_I 5) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_600 : span (Z_I 5) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_750 : span (Z_I 5) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_900 : span (Z_I 5) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1050 : span (Z_I 5) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1200 : span (Z_I 5) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1350 : span (Z_I 5) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1500 : span (Z_I 5) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1650 : span (Z_I 5) 117 1650 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1767 0 = true := (@span_join (Z_I 5) 1650 0 117 (@span_join (Z_I 5) 1500 0 150 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500) h_5_1650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_0 : span (Z_I 6) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_150 : span (Z_I 6) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_300 : span (Z_I 6) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_450 : span (Z_I 6) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_600 : span (Z_I 6) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_750 : span (Z_I 6) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_900 : span (Z_I 6) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1050 : span (Z_I 6) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1200 : span (Z_I 6) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1350 : span (Z_I 6) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1500 : span (Z_I 6) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1650 : span (Z_I 6) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1800 : span (Z_I 6) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1950 : span (Z_I 6) 150 1950 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2100 : span (Z_I 6) 150 2100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2250 : span (Z_I 6) 150 2250 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2400 : span (Z_I 6) 150 2400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2550 : span (Z_I 6) 150 2550 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2700 : span (Z_I 6) 150 2700 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2850 : span (Z_I 6) 150 2850 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3000 : span (Z_I 6) 150 3000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3150 : span (Z_I 6) 150 3150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3300 : span (Z_I 6) 150 3300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3450 : span (Z_I 6) 150 3450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3600 : span (Z_I 6) 150 3600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3750 : span (Z_I 6) 150 3750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_3900 : span (Z_I 6) 150 3900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4050 : span (Z_I 6) 150 4050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4200 : span (Z_I 6) 150 4200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4350 : span (Z_I 6) 150 4350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4500 : span (Z_I 6) 150 4500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_4650 : span (Z_I 6) 2 4650 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 4652 0 = true := (@span_join (Z_I 6) 4650 0 2 (@span_join (Z_I 6) 4500 0 150 (@span_join (Z_I 6) 4350 0 150 (@span_join (Z_I 6) 4200 0 150 (@span_join (Z_I 6) 4050 0 150 (@span_join (Z_I 6) 3900 0 150 (@span_join (Z_I 6) 3750 0 150 (@span_join (Z_I 6) 3600 0 150 (@span_join (Z_I 6) 3450 0 150 (@span_join (Z_I 6) 3300 0 150 (@span_join (Z_I 6) 3150 0 150 (@span_join (Z_I 6) 3000 0 150 (@span_join (Z_I 6) 2850 0 150 (@span_join (Z_I 6) 2700 0 150 (@span_join (Z_I 6) 2550 0 150 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550) h_6_2700) h_6_2850) h_6_3000) h_6_3150) h_6_3300) h_6_3450) h_6_3600) h_6_3750) h_6_3900) h_6_4050) h_6_4200) h_6_4350) h_6_4500) h_6_4650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_0 : span (Z_I 7) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_150 : span (Z_I 7) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_300 : span (Z_I 7) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_450 : span (Z_I 7) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_600 : span (Z_I 7) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_750 : span (Z_I 7) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_900 : span (Z_I 7) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1050 : span (Z_I 7) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1200 : span (Z_I 7) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1350 : span (Z_I 7) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1500 : span (Z_I 7) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1650 : span (Z_I 7) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1800 : span (Z_I 7) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1950 : span (Z_I 7) 33 1950 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1983 0 = true := (@span_join (Z_I 7) 1950 0 33 (@span_join (Z_I 7) 1800 0 150 (@span_join (Z_I 7) 1650 0 150 (@span_join (Z_I 7) 1500 0 150 (@span_join (Z_I 7) 1350 0 150 (@span_join (Z_I 7) 1200 0 150 (@span_join (Z_I 7) 1050 0 150 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050) h_7_1200) h_7_1350) h_7_1500) h_7_1650) h_7_1800) h_7_1950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 49 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 49 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577745408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 254 9 (fun x : Fin 6 → Bool => (17213016027577745408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (15 : ℕ).testBit i.val), by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

end Leaf927

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577745408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 11]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577745408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_78316__k10

theorem PEqualNP.Outside.V_meta_78316__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577745408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577745408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78316__k10.upper, PEqualNP.Outside.V_meta_78316__k10.lower⟩
