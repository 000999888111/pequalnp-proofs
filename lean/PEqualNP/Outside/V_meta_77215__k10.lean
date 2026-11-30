import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77215__k10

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
    let e := fld (PT s) 28 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 16 0 (NN s)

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

def f_B : BFn 6 := fun x => (16909548206900166784 : ℕ).testBit (tableIndex x)
def rows_B : List ℕ := [28, 5, 58, 6, 41, 38, 11, 60, 17, 5, 48, 19, 35, 17, 41, 26, 35, 54, 10, 45, 6, 45, 42, 12, 54, 60, 19, 54, 11, 19, 25, 11, 45, 45, 58, 35, 60, 54, 22, 25, 25, 45, 58, 58, 42, 45, 13, 25, 35, 37, 54, 58, 11, 19, 20, 20, 37, 38, 60, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 11, 13, 13, 13, 19, 19, 22, 22, 25, 28, 33, 35, 37, 37, 38, 58, 60, 29, 7, 62, 14, 57, 39, 43, 62, 21, 21, 49, 27, 39, 49, 43, 27, 51, 62, 14, 14, 7, 49, 43, 14, 49, 21, 7, 14, 27, 49, 27, 14, 61, 39, 14, 43, 14, 39, 21, 29, 57, 29, 27, 51, 14, 43, 21, 49, 49, 7, 55, 57, 7, 21, 21, 49, 39, 7, 61, 7, 21, 49, 7, 14, 7, 27, 39, 43, 7, 14, 21, 23, 39, 15, 39, 15, 7, 14, 15, 23, 51, 7, 14, 21, 21, 49, 7, 21, 49, 14, 43, 49]
def pool_B : List ℕ := [0x78060046417467, 0x3c0b00c5f17467, 0x20010186717464, 0x30080186219c66, 0x580c00c5f17462, 0x202e0186717464, 0x300602c6619c62, 0x480302c671745f, 0x5803030621745f, 0x10060786619c62, 0x20010186717c64, 0x782e0186717c5c, 0x2c010186717464, 0x3c0b0446617c67, 0xc010006417c5d, 0x10080186219c66, 0xc400586217c5d, 0x30030586217c5d, 0x3c0302c671745f, 0x2c0303c6717c5d, 0x440078671905d, 0xd81202c671745f, 0x58550145f17462, 0x12078671905f, 0x58550d86417c62]
def xs_B : List ℕ := [0xdfbdfdf7fffefeb7771ff731e9f98f3933e38bf4297b52, 0x647ffbfcb163c3edcdfd8ee6478e0fc23d1c6cbd57986c, 0x2defff5df7652f78e9e13afb9677f007c662730bba02ab, 0x6046a2a8408379dd8cec8ddc1878000418ff97d2ecc0d5, 0x9b980c234edcfc17323af95c1f800004ec8df46f02ad85, 0xd21050c258da92b216374f4fe00000070f3e3f0b6b54b4]
def NN_B : ℕ → ℕ
  | 3 => 3
  | 4 => 9
  | 5 => 111
  | 6 => 1049
  | 7 => 981
  | 8 => 53
  | 9 => 1
  | _ => 0
def HT_B : ℕ → ℕ
  | 3 => 0xdbee8d0fd817958e8f101143
  | 4 => 0xec3912acb4bb94a4996a98ae690e3ad6586952784cd0cec6415655182006b68b019a1075
  | 5 => 0xfcba5b5ffc7a6401f9e142eff98c9c70f8d0f607f8a09227f852a873f6610e64f61a96a7f3c38da8f385fca0f16ce96cf0307d79ef53035fe95ff7bbe81e859be6e4919ee1507638dd62a6a9dd58d0d7d84005ffd82e02f3d7ba025ad7061202d533880dd4d846b2d43442a9d24cfa5bd113065ecf64ede8c99d5d4ec33320bfc278b143b900e4e8b7d12605b3c3a58cb00290b3a47bb159a41bc3e7982f051f96ff06ee919fd47090ac58309014021b8f0ff8ed8f0f8ee68d53eaf68c2ebffc88a147b1825a73d780fe2e9e80fbac9c7cd5b4017c7e37ac730dbcd4729e1856727c5227726c33656f34258b6e53d0756e32ca566c8acf9667f1fba16701d8796664f81564c47aa35f3b25485d70ec7d5d1b54635b742d0e5860e2585740d31553e58616535663ce4e78d69c45b239ec441ab85a4377e4323e02fbcc3d84d88e3d7af3a23b66b6e237a9f1bc373b6884325fcb7b2f4dd5e92dbab2062d07bafa2c5553b02bdbd93b2bcdc6fd2a613df628b0d3332667f64225747a02252e0245249c6a80238b970520f1b4a62082b03d1b59b62019bc559818e679cf11e496121113350a109f99d51063e1d60e27d0010b202966042d94c503ce0bab
  | 6 => 0xffe6d3a9ffcedf1effc73a6bfecdf6bdfecd383dfeb63b4ffe8f4fcbfe51cab7fdeb8960fdd98654fda511a3fd86eb03fd6585bbfd0cd900fcdad312fcd35979fcc646cdfcc117d5fcb19563fc23a63bfbffadbdfbf00de0fbeda322fb495e70fb10779cfafffc87fae4637dfadf0b6efa763398f9494e5df8a950ecf893d038f88e6b9ff85fd8adf8167697f7f87dbcf7b205fff6be89bff6810c6df61c328af61a96a7f51b6f80f410a388f4030aaef4027a1ef3c38da8f35f79b9f33cb589f31fdc0ef31ba19df2d800ddf2a52046f2803952f26ccd09f1d3c777f13bc485f07c0c03f03b1cb5f033cccdf02a48cbf0293053f005d24deff4e6d9ef85e270ef7f7188ef7ab5ecee0fff0aedda96c4edc6540fed9a7fb0ed5734b9ed4459e1ec6b6ba6ec5d72c9eb915094eb84813ceb616c09eb3c40afeb2cce09ea466128ea03d64ee9cf7d79e987aa48e9344d80e8f443c6e8dfacd0e8daf134e8b3492ae86ac096e82434a4e7d3486be787d4c0e77dc8fbe762b85be725ed71e67f3e01e663bc19e65842a7e646572de62ca6e5e600778de5917598e55f99c6e5598f65e4fb87c9e4de9a20e472915be4653ac1e3effe86e3b5b506e3a69c70e38201b1e35094b2e34c5628e32dbfbfe31ffc1ae2fbc276e2e7e590e2e3fcdce2a68d62e29e691fe295830ae29488c8e2446608e1702a0de01e8010e0170d92e016673ddfb87defdfb29edfdfa7e082df8ce22ddf6683c1df6372eddf60b2d5df376282df0326fadec4d1d6debfd50edeb9caadde970ee1de0267d0ddfcf2e2ddcc58ceddc2a962dd932084dd04c6eadcd33031dcb381bedc5e177adc44e8c7dc2530a6dc07610fdb160849daad1f65da9b1e31da235b99da0d2fb3d9b9893bd9aad0efd97ebb58d9458461d8de1587d8c6bf09d8979dcad8942f1cd81ef8d6d782b166d74739c7d6eec3a1d63be3edd633986ad5f11cebd5bc78a6d5ae1414d5a5240fd5679c57d50baf9fd44a62f0d4158c61d3e2d313d317fa99d287ffbad263f9e8d260f4d2d1f47ad9d1f29cf0d1b6f5c5d175c0a9d1591d77d1542e23d0d94ecad00221ebcf4fd5a7cf3188bbcf14b413cefc3773ce80cc6bcddd5e7ccdca6859cd3bdf9fcd304a9dccbb804bcc7ab6c2cc47f452cbe8fcf1cbe83b02cb5da8cacb3b1ccacb17310dcaee5d80cacc8316cac2c1beca969266ca54f7afca271fb4ca23b4cdc9f5b49fc9f465dac9efaa3ec9d78b6dc9c74748c957a219c9345845c92b71bac8a52c2bc7d50ea0c7841181c73d99c4c705b74cc6cd2725c64a1d84c61d87c3c5a82f9ac594332ac586e4c4c549af14c4d7a5efc4bb557ac3fc9e9ac3cd7d5bc3a941d2c337c6b5c332f627c28fb32ec2245aaec1c3be43c1752a18c13549e8c12bc69cc0fe0ea6c0cd36f9c0bdc440c09d7be8c078c9e2c0756bdfbf96655ebf812016beaec2e8bdf26d39bd9b92cfbcf5c4e4bcecd556bcc3b866bcc2819cbcad3dc8bcaa8a4fbc930024bc834828bc6b7d0ebc2aa3febc045303bbeedd56bbb873c7bba3a441bb8495f6bb387379ba397940ba0267e7b9ed1815b9cd05f5b9ab0969b9831925b96d8455b9133e0db8f6a0a6b8a07cd0b82a0b18b7d5ef28b79f7fb6b789d797b75edc30b74b57d1b71e1a93b6cb42a3b6b01ee4b6842388b67c5561b657db91b650b7c0b64d109eb5ea63aeb5d7bf1ab5bf857cb5b92efbb58adf46b54f189eb502772cb4f41205b3e354f2b3bf192eb399b488b3686dbcb2e85b68b2cdbf9db2cbaecfb2b18860b2737955b1e47b41b1da435db1b75cabb1b63f79b1ace603b155e817b127d470b0de0f2bb0ab6dd7b0a6067fb074074ab018acccb009bda9aef8330baec10b23ae941dc3ae4ccb12adf25f88adcc0d8aadc81da2ad8886a7ad5f4b1ead4e3d27ac8e347fac2bea17abbc43fdab6c6a6faaff22fbaab2fadbaa8d49f3a9f7ad93a9ee8659a9d44292a84485bea7d511fea792d326a744c619a6df6fd9a6b1680ba6229d1aa5efc687a5cffe11a5a57bdca5917572a4ee2765a4db9bf8a4b95931a4b0c7e9a44c7fbfa42c8037a40a287aa3fb7ab5a33774e1a302c784a2e982e0a2813762a27e71f9a276ac78a2014015a1ebef05a143718ba10204afa0c0bed7a0ad2f36a076646c9f8fd55c9f45b23a9f0ce1359ecf94199e3bd7409e351fa29e1b9a889e103c979cf019b59cd9eed99c994f009c778ae59c65d86d9c6302cc9c4cd3909c259d269bb9844b9b9b82a99b99e3829b1049349acc53889ab7bc929a823d5f9a623ff79a4e2d289a0a3b699a07aeeb997d8ace994dbef5993836b498fe0e1f98de630098ccd5cd98aba9ba986010db985294e798499bb7982048df97cf3b5c978fd41f9761c9a8974b868f9736b1eb969f9850965c6ce89640acaf957eac3294d2127194c4b0ee947867b5946c988a942d16cb93eaf3b093e278a793de4db79393ee719322f8ff92fa94dd92ddc61692523e99923652f791f706e591ad2dbc919fd4709164f1ef90e08be790da96689097e4d08fe4e5f58fc94fcc8f93edda8f8ba08e8f38e7cb8f21ce308ea93c298e798ce68e7404288d9e03568d9d7f028d99fd778d00ff1f8cedf14b8c922a888c6fe7c18c3bf7d28c1b46d98c0e5f238beadb938b71e64b8b48770b8b1600838b0d69048afe777e8ae8fb9c8aa4d92c8a6ffe048a6fad8c8a2819358a11198a8971b6d18952c535893a5efe89298b14891b50b888f4292288af9b1087fd862387c92cad8798e25d8790d314871ccffc86fe3e9e86be5abb8610ac5485f265d085981f8884e6a8a9847ca1e884763bcb845eb2c684572348838f05878388547d83832885834f1ba4834dd06b8345a371832a236b82f4dde882c6d7c48209687281313898811fb06f807d0b448062384a7fb56e3e7faec65b7fa5a02f7f50904a7e1825e97dc04ac47d9bf9e37d77bbd67d57a14f7cf8e8c57cef40cf7cec56767cafba877ca5deb97c8a5eb37c5519307bcc08e67baaac087b651a547b55f5ff7adab2a47ab50f4a7a938d9c7a5aa6c879c2629a7915a98678f24f11789124f877cd3f2077803f5c7760a5c376fc352b76b9f6537692104376810f7f767f96a07666539b76052af0750fd6777494daf8745f6aa5742a08b374154a9273229de27319cb7b731248f57303d7c472b7019a72a361907200e3b4718d33b8718d00107156b41a7131dcdc7101f7fa70f362156f87a8ff6f7dfbf96f1ccad36f1407806eeeb8f16ee933026ebbbaef6eabe9c46e7b83026e38eb146e303a1c6e2b897b6dc8c0476d7bb4036d5ca5b86d42b14c6cc721256c2ab98d6c173ce26bb2ead56b623f576b4594176aceb0686a854e526a3e441e69f3feb069dda79769236793686aef556825206067e59a1867dc038967dbbe4a67699a14675c2ebf6732375767071eda667c2d7d65fb61b365ceb47965a90391658af4d56572029e6571c44a6552887364e8b61564dba4c464a5cf5f6488083f645a5c7b645044b3644b891764044fb863d4568263d2ec4f63cf3d5a63ae7f2d63928f1c635439f863305bef62f0cb9c62b69c75624a1c2c623605b162323840623214bc6211355861a75a786191c44e6162c54460d450e95f7eb8a65f4b2a235f3b25485f3312e35f1734535f02ad1b5eb2c3bb5eaae2015e587d735e48f15d5e3aa6b65e2b0a3d5e0520ab5e03f9d95dba97c35d9b43975d55751d5cae60f85c6aaf095c18cf555bd543c45bac52545b2915d25ad14ab85ac3008c5a348c315a3029aa595c1778594a106a5919c2f158d9cb1258c59b365810ee35580bbf44580b4edc57abc39f579ae1fe574d1c7356cce092566a49a4564806dd55b946b0552e0ea5552a039c551b1f7954f9594a54e93a8854b1cb83549b3d6c5475ade953dad0b7539c35095366356752f4535152b33e5b52aa4bb2526cc69e5200d71151c3b37951794a5e5120f9975107234450d8343a4fe06a8c4fca84ec4f7b1d934ece86fe4e8a19894e3b128e4d2bf5ec4d278da84cf528804c52662d4c2d3b804c1379a34c0a307a4bcd01e64baedb464b326a2e4b1ffd634ad985a64ab03d5e4a3e2afe4a3a576649f858a149ef1a3849954684497ed0ee492528d348f89a1448f0775448cabfa9484806ea47715cf6474c3bf4470b235546b93bab468d9fe94687c8f046617091462e339e4602154545f8e01d45da335c45c092ca45ba886945b96506458d76c8456a6bc244f25ec644a636634468f302440ebca143e8c700438f2471434a6d1c42adea69428e090a4281f5e142694414423ca2a8422afaf141e909f341d470e5414391e040d6545740ba34f640ac7127409bc9794088a12a404c36373fcd67fa3fc77cc53f985b863f5daa673f10b0483ed1dc763ea85e983e2ac75d3e1b44283e10562f3de02b433da2a62f3d7af3a23cf70e243cee10453c685a133c37d0dd3bee44523bd7b9963bb8277d3b49453b3b38ea833b34ac2d3b00647d3acec5223acc38e43a797f523a5c76c639ac717f38b7b381388f17a5387d6a013838c97038045a493779f1d7376e425d3702e17736fb04a136f52dd936beb86b369586fd364e4b8d3646c4cd3622f77f360f6537358b5e193576cd2e351f631c351db33334de1c3834d92d4034d50e72349925cb341562763414fe7433817fa83373e7d9335a1af132e8f8be32e3e3b432c2000032bfe64432bbefb432ac6b0f3217eec931dda54931bda8813140a81b31344ddb30fb772930f7152f30df3df630ce7da530cbacc730c35659305b3fe92fdb01652fa6d3952f2aa78f2e7dee7b2e541e572e3e57802de7a6bf2dde4cef2dd3b8c52dcfd0c52d2832ad2ce1baf02ca8ed562c223b482c0eeec22bf2615f2bee3eb02be954742b1616742af71ed62a9feab8291e71be288ae2d72841b17827c6dd03279a541c26b4313d26a22fd2267dce4a2667f64225cef1e525916cd1256f2a0a2544da75252e024524e2511024dfcb19244c6620240f38442400260023d8f376238418fb235457a6233fb3fb2265dec52215315521eb0d6121718f42202e467120215fcc20013f4b1ff75e621fde09921fcf055c1f8cc6551f381fd61ef1a8191eb75f391ea3ab571ea03d721e7c796d1e4c158d1e4a903e1dfe2bd91db031ed1d1384da1d02fd5c1c8b9d021c0c91ca1c045d361bdaeeb11bc61a0d1b2cb8591b000dc01ad051b81aa0bf0d1a9a72441a367a6e1a289a5919b889a819b3ce0c19ac6f2319617a9319436c0b1931800618483d4b18302bf918179a8117d39aaf17ac2b9317581ad917531c2817186cd2169b927715f7e0b915f5179015dc00df15added515accae4154fa1241531f9fd14aa9a691443e3fd140e157313cdc7a013c0c26813921ff7136d65a0133861a7132ca7d312f25e53128cf3d812174e0c11ed8ad711e5bf3e11c14a7311b5fd75119c6dc51190674111675e2710c74c6210a5099b10915ac71065bf0510398fad0fae83f10f98b1e60f92a7850f12ea850f0d062c0e0eabd30da5a7e00d7723110d74dcf40d36f4520cd117b20c9b104e0b34273a0a602faf0a2787aa09ea409c09d2950f099f9be109707aa20886ce290873ba400871253e083e584e0803d4ad073adc9406fbf99e06fb35c006db024006cb22fe06bf72c206bcc5a306a804aa06a625db068698660640792f0625cab0056dbb7a053c94fc050468de05024b7c049a22f704975a2404825b7404794b9c0444d6600430d7d503f323d803e757e203c06af70390568d0363c08803265ae2030e2a0f02c36af8028fd29d02813e1e025998440231fa4f01e9232d01e7097101d1608601b03c5901905dff0178c48a0162fdb30150b5ef014feb88014d6986005b71080057408c003179a000066123
  | 7 => 0xff82834cfef86938fecdf6bdfe8998e8fe51cab7fe43212bfe3fb27dfdf93ac0fda6fc03fda511a3fd1d5850fcda3e5bfcd8aaddfcc113aefc7b976efc6c03c9fc319118fc30d52afbf00de0fbba87dcfb495e70fb13f090fb10779cfab76d62fa2365a2fa0ab44ef9c32809f98d231df9570dbdf8a30db4f873fa93f85f5317f81fc613f8167697f80f7d49f7b205fff7af011bf7761a47f707374bf6b5ff6df675e010f63a79a3f5fe157df49a634af45733cbf43725bdf417a8aaf3e8ef65f39a1779f388e1ddf3455aaaf2b74905f26f4578f25dd888f2419c58f2106a91f20faea3f1ee6c8ff1342a6ff130fbb9f0c0ce2cf06e451ff054e80aefcedf09efa13800ef8718c5ef18176cef03257aeef686afeee6eeadee8aa7f9ee7bf0f2ee1a7d2cede576b5ed524f06ece91d25ece137ceec77bde7ec47ce72ebc90b24eb9750fceb7d7b78eb326825ea6d7a7cea51a881ea31fe60ea2618f2e97900bce971a516e96cd42ee92f1a51e9250179e8dfacd0e8daf134e8be6b6fe899c010e86e3729e7a3e42fe77d7855e6df021ae6c1dd7ee64d1e98e5fac076e5a44558e5801179e5771caae54093dfe4f78c44e44427a3e4330d4ee42057bae41f9bcce3f04df5e3a69c70e2e7e590e2cb5fcbe29b3edae29488c8e2713bcde23d16dce217006fe2049849e06a905ae02a8923e02218c6dfb87defdf8ce22ddf841106df60b2d5df57da35df4d883bdf415742df2e9c86df2cac74df0df3cadf0480a0debfd50edeb9caadde35ecdbde32115added2896dd359930dd21b9e6dd156aeedca83336dc5c581ddc529fe5dc3fba6cdc2fa6e9dc1e209adbc65580db938fbbdb902078db1f6d58da9f9566da6041d1d9b50982d97f3222d9505cbdd91e70f4d8e228ffd8c6bf09d8979dcad87074ffd85d0bc1d842e137d81efcb6d81bf055d7b33c87d7ae0f8bd78ffea2d7463e31d712bca6d6da50a3d62feb78d628ce46d5b9bcacd5b2db2dd5679c57d52c61b4d4b18c8cd4b17f0cd464f9e2d3fe5d02d3eebdefd3eb6c96d3d47842d3cc020fd3c92d60d3340a08d321c549d31544cad2e44035d2b0d3f0d20cd69cd2030109d1cd3f02d1b6f5c5d167c75ed11fb102d11de0f3d118ae3dd11377cfd10aceb3d0f505e7d0362294cfef9617cfa22937cf89098ecf779826cee2361ecec0d7b8cebe7368cdfdd62fcddd5e7ccdc066cecd8890b0cd2f5a81ccfd42b3ccf0497accd446e6cc447b7dcbfab633cbe83b02cb57f857cb17310dcb0cf388cb01fa43caecf529ca722b01ca43d35bca2bdd7ec9aef967c9708808c896d23cc77cd3b8c73d99c4c73c4eddc6ff4287c632bc29c5dbef38c5a82f9ac59d033dc593ebabc530c25fc3a33c6fc38362bfc337c6b5c325ab3ec2d3c149c2d3055bc2230e46c1558a7ac136d1d0c0e8babec0b77a14c0775228c00dc358bff6abe0bff3dd79bf649e1bbf231195be9cbd04be90fda7be4b245bbce0b5a5bcdff9b7bcdde2cbbc53c084bc495760bb8495f6bb7fbbf0babee91fbaa31a52ba23eb16b9db0e05b9a12b60b96d8455b92628f2b9097066b8f6a0a6b85af73bb798385cb77a5b0eb74b57d1b7107550b6c79437b64d109eb6436831b6308ad9b60b142bb6011474b5e47d0cb58adf46b57dfa75b566694bb53f1f40b52fd91db429fdd4b413424bb3f8f93fb3bea113b3b85461b399b488b346bef9b2e93c14b2cdbf9db2737955b269abaeb256f390b22830d9b1f081f1b1ed6c69b15a77a0b145f73cb11d69acb09dc298b0505c8db01b30edb00d5e44afd14a82afb4d124af336248af0fa4cbaeeafbb3aec6d419aeb5d117aea910e4ae992370ae901465ad593487aca3d855ac33c6fbac2bea17abefd2f3abe2c410aba80c45aba1af35aabab2e8aa282549aa02a83fa9de3edea9d44292a8df470da8d78160a8bf6156a86e08a4a860c9a2a854268fa8094c2ca7ce74fca784d66ea639eafda5efb86ca5e6a3a1a5b83de1a48f58c7a484dc10a4381e02a35b1e65a2ec3b69a2adafc1a2239e76a19c0448a0bffef6a0befe6fa0b3dd0ea0ab44c7a08636059ffcacc89fb1760e9fa89aa09f72cc079f6921b09f4ec6ec9eeb07859ec12ce79ea7f07c9e9dd2729e9c4d239e6725519e4a072d9e3bd7409de719699dd67c1e9d5110449d0c29249c6302cc9c5df6309b072a139aeab0b59aa179eb9a9fcaa49a8d8e089a623ff79a44341e9a2e1de19a203a3e9a14185699c116629908e2d998ce21439899fa30988f141898676ad198365b0c97c3ecd497bdf569974ad3d196c7e2a296659ac895f0927995d2d54f95be317895141e6f94fb84da93e278a7935e9ad5933f2bbd91fa288891b251e890d644589099d6b89045e0b3904524c58fa187768f01471a8e9ac06d8e941b7f8e6ded918e6068b88e5e18bb8d7186b28d3668068c6c496a8c6b8d7c8c3b6aa08c071ce48bcf6bf28b1f16bf8b1600838ad6df408a83cf728a367fa089fbc81489da2d0689964e20896eab57895d1c47893e2223893cbd3789298b14891e05368906be0488f4292288f34ce888dad38a87ddbba187c66098878aeaef86778795864545ef861db3e185f265d0858f2dbf8557db0c8549f7e7852837a184e6a8a984dc3a9c84bdd2318489cd88848294ba84763bcb83b5879b83b0a40c8345a37183427f9382fa44bf82eb879182b0bd528258087b819b7a598197df4b8180c72581611950814c0cc680a8fd71807ddaba807d0b44800715387fdbf0527fc990247f4570597f3657c67f173e5c7e8bf05f7e1c8b3f7df3eebb7ddf591b7db742a57d8d50577d4369ec7d3bc4ac7d2436d67cf87bed7cef40cf7ce2adef7ccea2d87ca5deb97c9139757c0106f47bdf1c207b6e0dac7b2df25f7b28d1607ac6a2da79b3b90e7969d2a37954e37a7949f8f37929cb6c7915a986790b8164788df03378297f9b781c351877fc6f4377fbb355776f36da7759ac7576fc352b76c5e1637651667775aa9263757b4c317563ff94748e4f2d74154a92739d640373905df6736f70357361d7d673229de272d31109727dda457277cf2e72687b24724627c072017831716298d770b64080707aed3d700afd586fe9ae5f6fe61bae6f88408d6f72d1c56f3a29266eb8fef56e27e0e86db0ced56d38be896cfd9f4b6cb6a6b66c4441486c39234a6c334c516c173ce26bb2df106b99bd346b6c162b6a981e12693564dd6926e608687cfea9687cdf8d6879497d6859b50867dbbe4a67bf38856714fbb1668da9f2663845a76612dffc65fd80a1659cee9e657fdf4f6543dee764f9f87c64a5cf5f649fb2346477e9c0645faafd63f8595a635439f8632ec94361bf66a0619c0bf0610b720a60d7a68960d4ba7360d450e960258fc860045bc95fb9dca35f6c47f25f5160cd5f374eaa5f3144495f03a51c5ef36c9e5ed5fe135eb2c3bb5e48f15d5e07f5075dba97c35da5f27f5d39f3945d36b9f15d34602f5c93518a5c92c2aa5c2bf3935c007b715b92b0a95b65cef55b22508f5b1ec2f15b1866665aecdb1b5ae5a4415ac3008c5aae94085a3e84765a38d9645a37e1d15a348c315a12bbea59e15bee59b806c159a119a5593e38a5590f17665892eb2e5863e06458337edc581a701557692be25700b85b56ec2b7c569fb706569a2edc567cdcbe561f311b561eeaf2561389bc54fd0a5954de2641547efe395452d8445445df8953ee504a53e9dae153b24c22537b542652aa4bb2526cc69e525f73f6524ae88651fb031c5125f06c51237310511894ee50ece8c550d2ce2f50732ff3505da6fb504ee230502fd80d4ff5d2fd4fca84ec4ed338ba4ed269494ebc89814e54d8184e3e61894e1258554db3138c4d48055b4c840fb24c6d25304c5fb49e4c4e719f4c3a78a64c3027974c1379a34bec28184bcd01e64b8eaaa94af9a1714ae339744ad985a64936146248e25377489ea573488501b44832a4914826cb8a48237e8d480d0fa547b5136047b2f5604722d68247127655471239ab470accc146cafdf74687c8f046648a9846515da5461fa936460eb18645f91c74458d76c844ddefb0449c5a944399bff5435bb54e4323aa4b42f1c5fc422afaf141f3197341d48e5f41d3d271416d4aed415510ac40cb7ff040abf26340a9ae5240993d37405f05f74022457e3fb4ddca3f57f2843eedcded3da2a62f3d86206a3d7f1e103d561a6b3d4239623cb398e93bee44523b96ca143a3ed1a539d7505e39bf413f39ac717f3978996e3974411a396e1a423903bec538e8f31d384e09353847bc83381e9eaf3814358b37a421d63762f3d53712e188370a856e3702e17736e65bb236a274aa3689c74a3633730d361142663593b7433583fc71356e9f8e35443547349925cb34112e24339f0ced33817fa83368842233453939331f7c8732fda1d632eaf2f132de82d632b844bb3217eec931dda54930fec87630ce7da530c32f1d2f531a932f3607602f1bfe032ed217982ec7cc962ea6b29a2e8a75282e7dee7b2e3e57802e1ca89f2d746da82ce1baf02ca363b32ca32a7e2c6738ed2c5ddd1e2c223b482beccd682bda71a12b8886972b01db2e2ae391262a04e2142979340729475d9b2909f76828c9cc6a289642a8288ae2d72887ddf328272f5f27e0142327a3a46c277ce3e727537b58269865422670c8fb262b4acb25bcbae225916cd1256f2a0a25612ae0253aace9250ecf8a24f520d024f08582247fa8a4239c2532239025dd2383e8c6237a6fa72379e40f22d96f4f22d02ee322a339db228203f72252fcff221c3b4321f70f7c216307bc20d7b9bf20c0d62e205a4b0620574a951f9c86901f1cf62a1ef1a8191ed5af0d1ed4ec7e1ebf1d1b1e62de631e555c181e0b5c131dc1f9fd1d479cf51cc5c32e1bf90eae1bc61a0d1b574ac41ad9b9931ad3fa491a28a8021a07f72919cf37a51962c23f19617a93195e4782194fcb0918e2a369182bbcb81818506f18179a8117fb14bc179b7644179aba561793bcaf177f4add16e747eb16d2083e169269991631efee15c71d3e15b155b31584b039151a68fb14b3c5f71491f1201459f2431434359113acd233136d74d3133e0d7c12efdd4712a26cf111d7e82711bb70a411906741111b776111079ad710fbb18c10faf59e10defc9a10d8516f10baab8710708c7a0f0a09e80e0f4ee00df609ec0d7296280ce8d0280ce3e7720c87ffcc0c7b84d80bd82a4b0b72af680b0b1d2c0a62e4900a52d5bb0a3bf0260a3657e80a2787aa0a0b01e5096ba2be08b30fd906c3b320068d2a55068bb80506609c5e06570dfb064f65f3064422ba055363e805386593052d998d0506e60304e2e5e804cdb42a0498ff7d046b58740448e4820444d66003ee285903ee21a203e7d5500398938a0377dc3402edf3c902af9729028caebf01ede4c301ec54a701e7097101ab5842014b132c0114d61200aa790b00759700006402570061e666005b7108003b378c0031af340016714b00066123
  | 8 => 0xfe43212bfdf93ac0fda511a3fa0ab44ef7b205fff707374bf417a8aaf2b74905ece91d25e92f1a51e02218c6d5b2db2dd11377cfcf89098ecc447b7dcb17310dc73d99c4b2cdbf9dad593487aabab2e8a8094c2c9a1418567ca5deb97929cb6c6cfd9f4b6c334c5164f9f87c5863e064547efe39526cc69e4e3e61894bcd01e64832a49147b51360416d4aed39bf413f384e09353702e17736e65bb2339f0ced331f7c8730c32f1d2ce1baf02c5ddd1e253aace922d96f4f1f1cf62a1ef1a8191b574ac410fbb18c10faf59e05386593046b5874
  | 9 => 0x4bcd01e6
  | _ => 0
def PT_B : ℕ → ℕ
  | 3 => 0x22300042230001313
  | 4 => 0x723400233020009224001320400092030019341002f22400232340007312
  | 5 => 0x9821401cc213008e224008d2350088214008722400852250080225007d214008630100702240068214006421401047410104a2400a710000a2100002e2250013225014f20300a7742008435201722240256203028e204012a214022f21400a7a3400a2a3401de204002422300db2030046224010410000f723200db235019a3520104a23014122501b72310256202004d3130141224004923401a5214013b305004121500a2a3200a710103e922300052150004215025a102003f31203ac204016735201663510165352039920500c320300e2214025d23400ea232007035101a3204023a22500022100142205010e35100a7a3101de203003534101de205025a10000fd2210215215002320301bf23501a2224019f22500fd2200042214018322503ad3510007242010e330015f23400a710300a274103e820300a21030086351010410300a700000a27210084312026b22101db2120191101012f214024521300413420024224021824100e9215010410400a2102013d22500c721501a32050135224
  | 6 => 0x1fba2401d020601432060082330026720501f8a23008c22500e0216011c75100fc362000122303ad20601e02250105204006a10402e53600043105016c61302b42210158350000471001d71020134206003f260019c70102b1206038820602d92040062105028c320000c100008f1050271361006f235006e204011ca3500062200116a3500f721500e1350006a214039b360013c20500012260382350018620301ba1030186b210200b0203ad20500627040043104005e215005d2350057215005622602422060307305006f3210211a35017d204005122400af10001baa3400c0214001710500f9a2500f320600e4753028320601802040047214033c20602c61030004105006f325019c1030000105003d2140198225034835002bc103008b2160091213010720500a820400d1753025d360020ea0100c821400e4a15019ca3400e52060082216019110303c0105012c21600a5361036270400322240090b31005d32500302250017104033930500bb71001e5214027120400bc75302e5361018221500fb216030d3020191a34017520500b0613000c105007021600bb75000b9754018110200f9100007620301052050004104017a102018b36000af754002320201782350020215001f214006721601b33500004b10001c22401b83600181a24001921500ac75303d2603037d33000bca25001222500bba25016e101016c103018020500b9a35039c261017aa240333704001c3600186603012c215015e21500afa35015c101016ea15035f1000157102008f1000332740004b20601512320332b4001b835002f9304008f75100232030251100015ca13038f2040307306020b3610157a2400e3330000c101023f20600582150354a20019ca2500c46120106b4103c1204013a10202e43500139101038f206023d260008fa2500b9100037936001372310113340012b10303d210001793040127221002e214013c2030209202011333000f0206005a215018e204005b201011c102012ba34000f310003b361036730202a1a31002bb410181a150201206011610101853130037214005c75400a02150056214012220403823300047206001e2140110226011ca24001b310013220600723300116a140356b410040205039e203034c101016ea320100103016ca24005ca2502a1614000221300832050235340016821400ea710015ca2400f91010157a1501093600100a3400223610226206032210502e43300000b4102bc102003133001d520601e720400f9a14026036100ea1020108206038236000fb21402b4220022a205031c20402213210091216037810501f874102262040094204008b32000e4102014220401963600135206020e103013aa34034c61400e021500eaa2400dc30101f52020004a2003221000093350008136000e4a240019203005c613012ba2503d320601b23300322104001221400cf22100d1102024036103be10000cc235035f105007620601983510101303005022100c7101000c71400c6210033120603aa203000920100c4102024aa3100bf210024ab510116a3201b834001ae20501f7305002520600bb10302e310500933600270352009121500b910100c7a1400c92230251a030060205011c100028f360000ca2100b010300af10101a620500bba310100a2500ac102024a61400a7103030e3300259352008c21200fe21500b0a340076205009c225009b10300a7a340106a21011c624028133002603600055204028f3400116614039d21000b06020090102008f1030214360001621502b5b0400f1305009ba34014b20500a0213019730402b810200822150128330007f2160343204020ea210090a24002e21600dfa24020eb41022434000b7203000060300dd2050075102027520600392100357100013c2060249215023410000afb2100d2215005432001aa2150161206032a210001e21600c7a25006a10103b7205034a22500672150068210020e6130357a3003b5330017a75102d220500bba21006021500bba2402e3102006210302b8104035c206006a10000ff20400b9a32016ea30005c103014b204006aa14000221602dd105005423500b0a250062a35032f22500dfa010308225012ba21022a206004b2050161204030822000a7a25001320501103610051360006a62301e6221017a10302b821401caa430207305004310201cab53001e21500eb361020e102009ba15026e20300c8216020510002f1224012e20500b6350020010000162100043a2401052060035216008fa2400553210256b040072340005320601b5a13007135000e630201571030250360000221501b5b5302b810501ca63103c93600013206002b103016e704019730500d936001a4240012332001eb705014b2230267204003921401f730401eb103009c350007c20501001000021206002ba35001f22501b563400cf30102373600043b30001710303ab360013a10103823400267206013910200b636000ae204006aa350215205000c103011ca30002f2100062a210017a3402262050004103000010301af34002f575301c11010016214000ca35027e105017636000b5350018a3600005310009c36000962040004a34019c10000e730401a6206005034101ba101022c26101c170301b51010163360025a2250043a1502f5a2502db225010610301b62100221262006a61401b570402c6610008736001b721402dd75101ba6140086360020e104007f22001a821001a4330015ca2100f910300a02160175206010720602cb225010420400b23210060206004a36003d2a030251105013636102dda25031c2050181b3001952060197306039920400ea10301c5221008e2060079205012d22003312040186102008536000e410300c4740008320601eb1020064204018610301dab2400df1030063361003521200ca20402b4225028420101da1050131360014b20600d1103016f1020004a2502d92050000a2501c0360020010401543500359212006735000c71030001225016f101003021601c1b24005523202e310000c4103013720301ca105013a6210104361018d31201ba712003d36203b43600021202025a21600bc103037810001c42620094205020b23501c1105016f70400b910401eb101014220300ef36002a5a2501ba10500af231031933000af104026f361003e2320256b3101b510500192060090750008fa30014b20301da10400ac103006d205001221603b4350012e206020e1050185230027e7540265362024ab42003d302003631000642060107204013a10300e3331006c206000122001c110401e02140200105008e20500353600039216011e3040090103008f101027ea25016720501ba10401d02240188330024022401df360004620602152040028205015c75002642240350360001c350013a000000820101167500092221003021400fe214019520501cf360023322500751030132205004f304002ba21025175100162160106102038f205020c2140100102011c00000ea750000320100ff206012322101167200012210016f71501aa225000d20603ad20402082230206224016e10200f22060211603005c10400f91020251a25003c206032f30301a0225022036200afa3101060000205b4201ba613038520600dd20401283500199235018610500fb21500f8301008b360022d21503923600000a2101fe206005134000d2214005621601e6224008b212026a2150043103006620600f900000c4750015d35000ff20502ce3040062100006420501dc214021110000df10202a5100016f10500af614016e10503a5205027c20302572250043610036c21000d5206013a10400d110103d220300c7703001775201883600239203007021000b720401e6204006736000c7102013f350002b10400bc10101ca102024436000ca20600df00000bc1020093340009121401e5210008fa2101eb1000030215002b10101b122600af102018663401fa21301fb75303b434000bb100011610202453600161215004f305001710100af10301b510202582160066203005436102ef20500ac10100302100047204023462302a510100a7102000c10401e9224015c10000bc000001e2100106104014a2160004101024b226000f30500001040019205016f613010010501fba1500122150087340009b101003f361022920600af000007c20402422050079206013b215011c104000010101c5226009a220008f102012c210011610402ca303007920400d221600177020258215008a210026a210033c2050167204009d2020100104015d360011c224011f20500751010083204024b225011621400df10401283400177212015a230015770303b7206011336002d130500b72050017a31022a2040262304011335000d5205001b360006210200bcb04013f36000c7105028f350011c1050000100005c102017520402243500004a3101992210154226011610500fc215002e215005ca200206226006a75000b9102033c20400202030148221002e210027e100004f30602a5a24007c2030399205016920400b010500ec21500482020010240028133100bc7200043101005c00000e8214022436000a7105013a1000116100012836000c7100001320402b810000b7206017c360007c20600a221200572050078205033120501b7215009b10501dc216012c21402af10000bc104000221402ef204017422402dd1000072350018020601702230235360003532000d3235002b1020039215014436000cc22400a7100000b20600c822500b0104002ba20015836002262150259303014a206010121200a710400df105000122103b7204021c102002b00003073040258210009b10400b5214000c102021110400ae2240106100016e10000c8210006a1050004102000f3040036360032636002ef206015ca250000102021ca2400b5360020621303b834000bc10500dd20300bb1050211a42006210100a3225038b240000830201fc22500b9105008e20401fb1020072360021722402d920602b8a05017c35001f8102035c204029c204009b6020059261000c000009621403be1020094206017f20600af10501d0205032260301ba100000400000af63101612050000000
  | 7 => 0x5f43000db50002d340003475000112160015e120034b5000006020017e430015752001e4030017e50001860500311000007a04000410500031060002105001e102000670400022600002604003070300116160016a2600147040018b30001376400116130032f04001b7130005e530010a40001ea23001bb50000c2060002a60002e7040015e430032f02001ee020011a600005f13001da2400166050023f50000c606000ff200013a3600174010012724000c6030004a40000b6060005f140003105000210400281000012b600000703001b60400011050018a3000175040000102001fa6000166030028603001c100001870500036030004101002ba20000ff040012a320000601000ff10002d760001c1040001b500011763001b10100001000027b60002f1000008a600010761000fe230027b210000a05000f5000008a400009204000f753000e7640018604001ca46001ba1400207050027b5000174020001104001da300011a160000105000d764000ff53000c763001a1030010a3600031020002106001f605001ea14000fa15000ea36000b72500062030007621002b6150002703001f100001aa35001da35000210000083600001214000da260005b30000ae23000fe15001210000006040008b21000a404000ca060000215000a7530009761001e503000fe130001b60002e705001da50000ba32002db300017f43000d100002fb400008b600004b40001ef150013b30000af53001f604000da6000117100004a60000fe10000e100001ee53000aa1500246130032f0300011060009a36000f4020022a510011715001910100001060022b600008761001370400291000017e520023f030015f430034360000ae1500235000007761000f400001aa61000670300216050019a15000ae130018104001ba25001d60400027010017403001b703000b7060001a500034b6000171010005e230008a3600054050020b60000c7050010a6000067640023e500018a460020b400014604001c705000360600296210007a26000a4020017a13001810000161010004714001ba01001ba20001c6260006601001a610000a602000f4030015101000db300006a260002b510007705000a5040005e540016a140009a04001ee10001410300132100004a21001310200066040005e13000320500026030005e300017f200014a350018a2100072050013610000372400027610023f020008721000a40300291020012101000266000054020027b400025e400019a320030f0500226050011b30002b7100003a320002a260012a150005505002810100231000018a31000fe530019b40001b704003050000127040011215000876000111020025b03000af500010104000f404000020300017630022b51000f1020000764000e1020016a04001ef030006a030006206001c606000b6050016a250011a240022b01002160600175030010a420024e2000162040005403000d103000c205000fa24000c102000ea21000af1400066060001703001171600006050001a26000ae530000a360032e31000b1040032405002b7040014a26000da310005f3000016030013a350017e530032500000ca24000a5000005e50000ba41000a102002fb6000317210009104001a705000c7060030e230002b3100304050006205002f7650005f5400271000012a3600316050025f5000146050009a420020b300004710002e7140007604002d740002d76100081040005f150030f03002fa36000461400071030022a200011a150032f050017f420008a450000724002e610000ae04000d614000e60400054040010a350024e50002c7630028a060000603002da2600061030007a340005102000ea35001c1050001a60001b10300072030017e40002b764000ff030004103000da250006a310005a240007a050010b40000ca050015f420029605000d604002ca260025f10000f50400096210024f40000ba360002a20001da210004a35002bb60000ff15001a1040011a50002ba260025e02000aa140009a35000fe54002a760000e6210017f30000b62100031010002103002270400007060004b200008b50000a4000010b300022a600023e03001ab600003a150002a340008a32002aa26000af15000370500177400003a05001d6210011b4000096040007a250013b600004b300013a500009a500019104001036000201010030f040024100001ee040006a060034760000ea5000297650006a210030e040006a250005a150010b600018105001f102000270400012250024500002fb300009a2100011010011350000010100066030017102001ba600004b600028764000ae100004a26000ff500029a36002ba300027721001ef500001a1400055040029206001da040000a150017f12002db40000671400161030002a0100267640004a300004b210001100001b613002540400201000006a050028a26002575200296060031606001510200227050027b30002b6050027a320004615000af4300341000024e1300244040025f5200186210015f120024753001410400131040026a260023e040003a360002a2500216030025f400025a150008a500025e4300107600024f5300076050004b5000326020017e540024e030007a030025e150024a2500175010027a300013a51001175000121040025e12002e703000af0300316030025e030000a030000a210024e25000ae500022b20001a7040024e23001a1000005f530014606000fe200010b500001a2500155010007206002162100116150000a320011103001aa600002a41001ef10000760600255040024f10000f103000e104000fe040001b210012626001c7060022604002b6040003a210023e23000c60500237530024504000d104000ff23000c1030005a1000007040005f10000b1050023f530017e200021a060017750000910000016140004a2000254020006706000061500227640017e41002160400006210023a150000206001a615000a103000af040017f500002b410016a030005f2000217140001b40000660500244030004a50001a7030017f540023e15000ea300017e3000162030000606000af230032e040011a300011360001bb0400207250023e13002db500022a260013624000db600015e41001c1010002605000f5020024f20001c7040021a210011b60000ea60002ba600005f500002a510025f430011712001470600116100011a400020a3200234020002b210031604001d2040015100001bb010024f030025f020019b300013b510005e200007703000fe030002b600025f14000af10001a101000610400051030025e52001410200071000013103000c702000ae540002601000a5020024f240009a6000226030005f230025e1000041040034350001f761000020100254030024e530010a3100002040030e02001fa3000061000012a60000360200117600012b50001210300130000005f4000234030022703000ae03001ef040009b60001b2140009b50000d7040003605000ae14001fa36002d36000077060016a0500191020008a410007a0600296040016205002db60000310400021010012000000fe5000081000029603001ba500008b3000111010004616001810100055020010103000f101000e1030007603001d1000017f40001a715000fa100003604000d1020003100000c100001b304000ae42000ff120025f030023e02002b61000100000001a400005e15001ab210002b20000b10300016250016a06000f000000e0000011b500023e530034b400001103000af54002d1000007a21000010400162060016604000c604000a101000f40500234040001b200009103000fe240005e10001da600023102000620400166060000205000b000000af120017e100002a31001e4040022a010032e050005e4000023610023a240017f10000ae02000a0000022103000fe5200191000009000001e650001ee0300081030005e52001d7610002b6100211030007102000a405001bb6000131010011a20001ea15001ee50000af02001ee4300047160011b20002010400037040008a300021a3500061020005101000720400007050008000001da36000f501001ee15000b603002fb500002a21000fe430012a500013a6100070000009a300028604000ae520032e02000e10500041020005f120004610000970400037030001721000662100060000005000001c725000d10500161000030e03000c105001b763001e4020030f020013b50000b1060032a3100040000005e24000a5010012b30001e5040034b3000101020028206001f104001bb20001ca320031a41001ba26000a104000e1010003103000210200091050008b400000a06001a764000161300027050028606001b603001fa450030e05000d10100046130022a25000a4010012604001cb30002e706001ef020023f04000b1010021a260030100000da50000b60400030000002000001aa26002da31001010000081020020a360007105002e100000910200211000005501000ba21002860500011020005e4300001030029a0600061050019764000362100051050005f240013100002bb300005e140004106001ef4300186060018725000810500054010032e0300010000006a040024f500017e120024e40001740400000000019a36001775200071040002b01000471500067050000a04001a721002b7050025e50000b100001ef140021206002bb200019b50001a7140017f520029a210018a320002a6100321000019b60000610100167630005104
  | 8 => 0xe12000040400007520000f520000a050000e430000e050000e020000401000050400004020000f430000f040000e52000040300001010000a130000a0400005030000f050000e530000f4200001020000f120000e5400005010000e040000e410000f5400001000000f01000000000004050000e130000e5100005000000e3200001040000f130000e0300004000000f5300001030000f320000e420000f020000f03000010500005050000f5100005020000e010000f41
  | _ => 0
def Z_B (s : ℕ) := bar 92 (Sgen 92 9 xs_B PT_B) NN_B (idxGen NN_B HT_B) id pool_B s
theorem z_B_0 : span (Z_B 0) 0 0 = true := rfl
theorem z_B_1 : span (Z_B 1) 0 0 = true := rfl
theorem z_B_2 : span (Z_B 2) 0 0 = true := rfl
theorem h_B_3_0 : span (Z_B 3) 3 0 = true := by decide +kernel
theorem z_B_3 : span (Z_B 3) 3 0 = true := h_B_3_0
theorem h_B_4_0 : span (Z_B 4) 9 0 = true := by decide +kernel
theorem z_B_4 : span (Z_B 4) 9 0 = true := h_B_4_0
theorem h_B_5_0 : span (Z_B 5) 12 0 = true := by decide +kernel
theorem h_B_5_12 : span (Z_B 5) 12 12 = true := by decide +kernel
theorem h_B_5_24 : span (Z_B 5) 12 24 = true := by decide +kernel
theorem h_B_5_36 : span (Z_B 5) 12 36 = true := by decide +kernel
theorem h_B_5_48 : span (Z_B 5) 12 48 = true := by decide +kernel
theorem h_B_5_60 : span (Z_B 5) 12 60 = true := by decide +kernel
theorem h_B_5_72 : span (Z_B 5) 12 72 = true := by decide +kernel
theorem h_B_5_84 : span (Z_B 5) 12 84 = true := by decide +kernel
theorem h_B_5_96 : span (Z_B 5) 12 96 = true := by decide +kernel
theorem h_B_5_108 : span (Z_B 5) 3 108 = true := by decide +kernel
theorem z_B_5 : span (Z_B 5) 111 0 = true := (@span_join (Z_B 5) 12 0 99 h_B_5_0 (@span_join (Z_B 5) 12 12 87 h_B_5_12 (@span_join (Z_B 5) 12 24 75 h_B_5_24 (@span_join (Z_B 5) 12 36 63 h_B_5_36 (@span_join (Z_B 5) 12 48 51 h_B_5_48 (@span_join (Z_B 5) 12 60 39 h_B_5_60 (@span_join (Z_B 5) 12 72 27 h_B_5_72 (@span_join (Z_B 5) 12 84 15 h_B_5_84 (@span_join (Z_B 5) 12 96 3 h_B_5_96 h_B_5_108)))))))))
theorem h_B_6_0 : span (Z_B 6) 12 0 = true := by decide +kernel
theorem h_B_6_12 : span (Z_B 6) 12 12 = true := by decide +kernel
theorem h_B_6_24 : span (Z_B 6) 12 24 = true := by decide +kernel
theorem h_B_6_36 : span (Z_B 6) 12 36 = true := by decide +kernel
theorem h_B_6_48 : span (Z_B 6) 12 48 = true := by decide +kernel
theorem h_B_6_60 : span (Z_B 6) 12 60 = true := by decide +kernel
theorem h_B_6_72 : span (Z_B 6) 12 72 = true := by decide +kernel
theorem h_B_6_84 : span (Z_B 6) 12 84 = true := by decide +kernel
theorem h_B_6_96 : span (Z_B 6) 12 96 = true := by decide +kernel
theorem h_B_6_108 : span (Z_B 6) 12 108 = true := by decide +kernel
theorem h_B_6_120 : span (Z_B 6) 12 120 = true := by decide +kernel
theorem h_B_6_132 : span (Z_B 6) 12 132 = true := by decide +kernel
theorem h_B_6_144 : span (Z_B 6) 12 144 = true := by decide +kernel
theorem h_B_6_156 : span (Z_B 6) 12 156 = true := by decide +kernel
theorem h_B_6_168 : span (Z_B 6) 12 168 = true := by decide +kernel
theorem h_B_6_180 : span (Z_B 6) 12 180 = true := by decide +kernel
theorem h_B_6_192 : span (Z_B 6) 12 192 = true := by decide +kernel
theorem h_B_6_204 : span (Z_B 6) 12 204 = true := by decide +kernel
theorem h_B_6_216 : span (Z_B 6) 12 216 = true := by decide +kernel
theorem h_B_6_228 : span (Z_B 6) 12 228 = true := by decide +kernel
theorem h_B_6_240 : span (Z_B 6) 12 240 = true := by decide +kernel
theorem h_B_6_252 : span (Z_B 6) 12 252 = true := by decide +kernel
theorem h_B_6_264 : span (Z_B 6) 12 264 = true := by decide +kernel
theorem h_B_6_276 : span (Z_B 6) 12 276 = true := by decide +kernel
theorem h_B_6_288 : span (Z_B 6) 12 288 = true := by decide +kernel
theorem h_B_6_300 : span (Z_B 6) 12 300 = true := by decide +kernel
theorem h_B_6_312 : span (Z_B 6) 12 312 = true := by decide +kernel
theorem h_B_6_324 : span (Z_B 6) 12 324 = true := by decide +kernel
theorem h_B_6_336 : span (Z_B 6) 12 336 = true := by decide +kernel
theorem h_B_6_348 : span (Z_B 6) 12 348 = true := by decide +kernel
theorem h_B_6_360 : span (Z_B 6) 12 360 = true := by decide +kernel
theorem h_B_6_372 : span (Z_B 6) 12 372 = true := by decide +kernel
theorem h_B_6_384 : span (Z_B 6) 12 384 = true := by decide +kernel
theorem h_B_6_396 : span (Z_B 6) 12 396 = true := by decide +kernel
theorem h_B_6_408 : span (Z_B 6) 12 408 = true := by decide +kernel
theorem h_B_6_420 : span (Z_B 6) 12 420 = true := by decide +kernel
theorem h_B_6_432 : span (Z_B 6) 12 432 = true := by decide +kernel
theorem h_B_6_444 : span (Z_B 6) 12 444 = true := by decide +kernel
theorem h_B_6_456 : span (Z_B 6) 12 456 = true := by decide +kernel
theorem h_B_6_468 : span (Z_B 6) 12 468 = true := by decide +kernel
theorem h_B_6_480 : span (Z_B 6) 12 480 = true := by decide +kernel
theorem h_B_6_492 : span (Z_B 6) 12 492 = true := by decide +kernel
theorem h_B_6_504 : span (Z_B 6) 12 504 = true := by decide +kernel
theorem h_B_6_516 : span (Z_B 6) 12 516 = true := by decide +kernel
theorem h_B_6_528 : span (Z_B 6) 12 528 = true := by decide +kernel
theorem h_B_6_540 : span (Z_B 6) 12 540 = true := by decide +kernel
theorem h_B_6_552 : span (Z_B 6) 12 552 = true := by decide +kernel
theorem h_B_6_564 : span (Z_B 6) 12 564 = true := by decide +kernel
theorem h_B_6_576 : span (Z_B 6) 12 576 = true := by decide +kernel
theorem h_B_6_588 : span (Z_B 6) 12 588 = true := by decide +kernel
theorem h_B_6_600 : span (Z_B 6) 12 600 = true := by decide +kernel
theorem h_B_6_612 : span (Z_B 6) 12 612 = true := by decide +kernel
theorem h_B_6_624 : span (Z_B 6) 12 624 = true := by decide +kernel
theorem h_B_6_636 : span (Z_B 6) 12 636 = true := by decide +kernel
theorem h_B_6_648 : span (Z_B 6) 12 648 = true := by decide +kernel
theorem h_B_6_660 : span (Z_B 6) 12 660 = true := by decide +kernel
theorem h_B_6_672 : span (Z_B 6) 12 672 = true := by decide +kernel
theorem h_B_6_684 : span (Z_B 6) 12 684 = true := by decide +kernel
theorem h_B_6_696 : span (Z_B 6) 12 696 = true := by decide +kernel
theorem h_B_6_708 : span (Z_B 6) 12 708 = true := by decide +kernel
theorem h_B_6_720 : span (Z_B 6) 12 720 = true := by decide +kernel
theorem h_B_6_732 : span (Z_B 6) 12 732 = true := by decide +kernel
theorem h_B_6_744 : span (Z_B 6) 12 744 = true := by decide +kernel
theorem h_B_6_756 : span (Z_B 6) 12 756 = true := by decide +kernel
theorem h_B_6_768 : span (Z_B 6) 12 768 = true := by decide +kernel
theorem h_B_6_780 : span (Z_B 6) 12 780 = true := by decide +kernel
theorem h_B_6_792 : span (Z_B 6) 12 792 = true := by decide +kernel
theorem h_B_6_804 : span (Z_B 6) 12 804 = true := by decide +kernel
theorem h_B_6_816 : span (Z_B 6) 12 816 = true := by decide +kernel
theorem h_B_6_828 : span (Z_B 6) 12 828 = true := by decide +kernel
theorem h_B_6_840 : span (Z_B 6) 12 840 = true := by decide +kernel
theorem h_B_6_852 : span (Z_B 6) 12 852 = true := by decide +kernel
theorem h_B_6_864 : span (Z_B 6) 12 864 = true := by decide +kernel
theorem h_B_6_876 : span (Z_B 6) 12 876 = true := by decide +kernel
theorem h_B_6_888 : span (Z_B 6) 12 888 = true := by decide +kernel
theorem h_B_6_900 : span (Z_B 6) 12 900 = true := by decide +kernel
theorem h_B_6_912 : span (Z_B 6) 12 912 = true := by decide +kernel
theorem h_B_6_924 : span (Z_B 6) 12 924 = true := by decide +kernel
theorem h_B_6_936 : span (Z_B 6) 12 936 = true := by decide +kernel
theorem h_B_6_948 : span (Z_B 6) 12 948 = true := by decide +kernel
theorem h_B_6_960 : span (Z_B 6) 12 960 = true := by decide +kernel
theorem h_B_6_972 : span (Z_B 6) 12 972 = true := by decide +kernel
theorem h_B_6_984 : span (Z_B 6) 12 984 = true := by decide +kernel
theorem h_B_6_996 : span (Z_B 6) 12 996 = true := by decide +kernel
theorem h_B_6_1008 : span (Z_B 6) 12 1008 = true := by decide +kernel
theorem h_B_6_1020 : span (Z_B 6) 12 1020 = true := by decide +kernel
theorem h_B_6_1032 : span (Z_B 6) 12 1032 = true := by decide +kernel
theorem h_B_6_1044 : span (Z_B 6) 5 1044 = true := by decide +kernel
theorem z_B_6 : span (Z_B 6) 1049 0 = true := (@span_join (Z_B 6) 12 0 1037 h_B_6_0 (@span_join (Z_B 6) 12 12 1025 h_B_6_12 (@span_join (Z_B 6) 12 24 1013 h_B_6_24 (@span_join (Z_B 6) 12 36 1001 h_B_6_36 (@span_join (Z_B 6) 12 48 989 h_B_6_48 (@span_join (Z_B 6) 12 60 977 h_B_6_60 (@span_join (Z_B 6) 12 72 965 h_B_6_72 (@span_join (Z_B 6) 12 84 953 h_B_6_84 (@span_join (Z_B 6) 12 96 941 h_B_6_96 (@span_join (Z_B 6) 12 108 929 h_B_6_108 (@span_join (Z_B 6) 12 120 917 h_B_6_120 (@span_join (Z_B 6) 12 132 905 h_B_6_132 (@span_join (Z_B 6) 12 144 893 h_B_6_144 (@span_join (Z_B 6) 12 156 881 h_B_6_156 (@span_join (Z_B 6) 12 168 869 h_B_6_168 (@span_join (Z_B 6) 12 180 857 h_B_6_180 (@span_join (Z_B 6) 12 192 845 h_B_6_192 (@span_join (Z_B 6) 12 204 833 h_B_6_204 (@span_join (Z_B 6) 12 216 821 h_B_6_216 (@span_join (Z_B 6) 12 228 809 h_B_6_228 (@span_join (Z_B 6) 12 240 797 h_B_6_240 (@span_join (Z_B 6) 12 252 785 h_B_6_252 (@span_join (Z_B 6) 12 264 773 h_B_6_264 (@span_join (Z_B 6) 12 276 761 h_B_6_276 (@span_join (Z_B 6) 12 288 749 h_B_6_288 (@span_join (Z_B 6) 12 300 737 h_B_6_300 (@span_join (Z_B 6) 12 312 725 h_B_6_312 (@span_join (Z_B 6) 12 324 713 h_B_6_324 (@span_join (Z_B 6) 12 336 701 h_B_6_336 (@span_join (Z_B 6) 12 348 689 h_B_6_348 (@span_join (Z_B 6) 12 360 677 h_B_6_360 (@span_join (Z_B 6) 12 372 665 h_B_6_372 (@span_join (Z_B 6) 12 384 653 h_B_6_384 (@span_join (Z_B 6) 12 396 641 h_B_6_396 (@span_join (Z_B 6) 12 408 629 h_B_6_408 (@span_join (Z_B 6) 12 420 617 h_B_6_420 (@span_join (Z_B 6) 12 432 605 h_B_6_432 (@span_join (Z_B 6) 12 444 593 h_B_6_444 (@span_join (Z_B 6) 12 456 581 h_B_6_456 (@span_join (Z_B 6) 12 468 569 h_B_6_468 (@span_join (Z_B 6) 12 480 557 h_B_6_480 (@span_join (Z_B 6) 12 492 545 h_B_6_492 (@span_join (Z_B 6) 12 504 533 h_B_6_504 (@span_join (Z_B 6) 12 516 521 h_B_6_516 (@span_join (Z_B 6) 12 528 509 h_B_6_528 (@span_join (Z_B 6) 12 540 497 h_B_6_540 (@span_join (Z_B 6) 12 552 485 h_B_6_552 (@span_join (Z_B 6) 12 564 473 h_B_6_564 (@span_join (Z_B 6) 12 576 461 h_B_6_576 (@span_join (Z_B 6) 12 588 449 h_B_6_588 (@span_join (Z_B 6) 12 600 437 h_B_6_600 (@span_join (Z_B 6) 12 612 425 h_B_6_612 (@span_join (Z_B 6) 12 624 413 h_B_6_624 (@span_join (Z_B 6) 12 636 401 h_B_6_636 (@span_join (Z_B 6) 12 648 389 h_B_6_648 (@span_join (Z_B 6) 12 660 377 h_B_6_660 (@span_join (Z_B 6) 12 672 365 h_B_6_672 (@span_join (Z_B 6) 12 684 353 h_B_6_684 (@span_join (Z_B 6) 12 696 341 h_B_6_696 (@span_join (Z_B 6) 12 708 329 h_B_6_708 (@span_join (Z_B 6) 12 720 317 h_B_6_720 (@span_join (Z_B 6) 12 732 305 h_B_6_732 (@span_join (Z_B 6) 12 744 293 h_B_6_744 (@span_join (Z_B 6) 12 756 281 h_B_6_756 (@span_join (Z_B 6) 12 768 269 h_B_6_768 (@span_join (Z_B 6) 12 780 257 h_B_6_780 (@span_join (Z_B 6) 12 792 245 h_B_6_792 (@span_join (Z_B 6) 12 804 233 h_B_6_804 (@span_join (Z_B 6) 12 816 221 h_B_6_816 (@span_join (Z_B 6) 12 828 209 h_B_6_828 (@span_join (Z_B 6) 12 840 197 h_B_6_840 (@span_join (Z_B 6) 12 852 185 h_B_6_852 (@span_join (Z_B 6) 12 864 173 h_B_6_864 (@span_join (Z_B 6) 12 876 161 h_B_6_876 (@span_join (Z_B 6) 12 888 149 h_B_6_888 (@span_join (Z_B 6) 12 900 137 h_B_6_900 (@span_join (Z_B 6) 12 912 125 h_B_6_912 (@span_join (Z_B 6) 12 924 113 h_B_6_924 (@span_join (Z_B 6) 12 936 101 h_B_6_936 (@span_join (Z_B 6) 12 948 89 h_B_6_948 (@span_join (Z_B 6) 12 960 77 h_B_6_960 (@span_join (Z_B 6) 12 972 65 h_B_6_972 (@span_join (Z_B 6) 12 984 53 h_B_6_984 (@span_join (Z_B 6) 12 996 41 h_B_6_996 (@span_join (Z_B 6) 12 1008 29 h_B_6_1008 (@span_join (Z_B 6) 12 1020 17 h_B_6_1020 (@span_join (Z_B 6) 12 1032 5 h_B_6_1032 h_B_6_1044)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_7_0 : span (Z_B 7) 12 0 = true := by decide +kernel
theorem h_B_7_12 : span (Z_B 7) 12 12 = true := by decide +kernel
theorem h_B_7_24 : span (Z_B 7) 12 24 = true := by decide +kernel
theorem h_B_7_36 : span (Z_B 7) 12 36 = true := by decide +kernel
theorem h_B_7_48 : span (Z_B 7) 12 48 = true := by decide +kernel
theorem h_B_7_60 : span (Z_B 7) 12 60 = true := by decide +kernel
theorem h_B_7_72 : span (Z_B 7) 12 72 = true := by decide +kernel
theorem h_B_7_84 : span (Z_B 7) 12 84 = true := by decide +kernel
theorem h_B_7_96 : span (Z_B 7) 12 96 = true := by decide +kernel
theorem h_B_7_108 : span (Z_B 7) 12 108 = true := by decide +kernel
theorem h_B_7_120 : span (Z_B 7) 12 120 = true := by decide +kernel
theorem h_B_7_132 : span (Z_B 7) 12 132 = true := by decide +kernel
theorem h_B_7_144 : span (Z_B 7) 12 144 = true := by decide +kernel
theorem h_B_7_156 : span (Z_B 7) 12 156 = true := by decide +kernel
theorem h_B_7_168 : span (Z_B 7) 12 168 = true := by decide +kernel
theorem h_B_7_180 : span (Z_B 7) 12 180 = true := by decide +kernel
theorem h_B_7_192 : span (Z_B 7) 12 192 = true := by decide +kernel
theorem h_B_7_204 : span (Z_B 7) 12 204 = true := by decide +kernel
theorem h_B_7_216 : span (Z_B 7) 12 216 = true := by decide +kernel
theorem h_B_7_228 : span (Z_B 7) 12 228 = true := by decide +kernel
theorem h_B_7_240 : span (Z_B 7) 12 240 = true := by decide +kernel
theorem h_B_7_252 : span (Z_B 7) 12 252 = true := by decide +kernel
theorem h_B_7_264 : span (Z_B 7) 12 264 = true := by decide +kernel
theorem h_B_7_276 : span (Z_B 7) 12 276 = true := by decide +kernel
theorem h_B_7_288 : span (Z_B 7) 12 288 = true := by decide +kernel
theorem h_B_7_300 : span (Z_B 7) 12 300 = true := by decide +kernel
theorem h_B_7_312 : span (Z_B 7) 12 312 = true := by decide +kernel
theorem h_B_7_324 : span (Z_B 7) 12 324 = true := by decide +kernel
theorem h_B_7_336 : span (Z_B 7) 12 336 = true := by decide +kernel
theorem h_B_7_348 : span (Z_B 7) 12 348 = true := by decide +kernel
theorem h_B_7_360 : span (Z_B 7) 12 360 = true := by decide +kernel
theorem h_B_7_372 : span (Z_B 7) 12 372 = true := by decide +kernel
theorem h_B_7_384 : span (Z_B 7) 12 384 = true := by decide +kernel
theorem h_B_7_396 : span (Z_B 7) 12 396 = true := by decide +kernel
theorem h_B_7_408 : span (Z_B 7) 12 408 = true := by decide +kernel
theorem h_B_7_420 : span (Z_B 7) 12 420 = true := by decide +kernel
theorem h_B_7_432 : span (Z_B 7) 12 432 = true := by decide +kernel
theorem h_B_7_444 : span (Z_B 7) 12 444 = true := by decide +kernel
theorem h_B_7_456 : span (Z_B 7) 12 456 = true := by decide +kernel
theorem h_B_7_468 : span (Z_B 7) 12 468 = true := by decide +kernel
theorem h_B_7_480 : span (Z_B 7) 12 480 = true := by decide +kernel
theorem h_B_7_492 : span (Z_B 7) 12 492 = true := by decide +kernel
theorem h_B_7_504 : span (Z_B 7) 12 504 = true := by decide +kernel
theorem h_B_7_516 : span (Z_B 7) 12 516 = true := by decide +kernel
theorem h_B_7_528 : span (Z_B 7) 12 528 = true := by decide +kernel
theorem h_B_7_540 : span (Z_B 7) 12 540 = true := by decide +kernel
theorem h_B_7_552 : span (Z_B 7) 12 552 = true := by decide +kernel
theorem h_B_7_564 : span (Z_B 7) 12 564 = true := by decide +kernel
theorem h_B_7_576 : span (Z_B 7) 12 576 = true := by decide +kernel
theorem h_B_7_588 : span (Z_B 7) 12 588 = true := by decide +kernel
theorem h_B_7_600 : span (Z_B 7) 12 600 = true := by decide +kernel
theorem h_B_7_612 : span (Z_B 7) 12 612 = true := by decide +kernel
theorem h_B_7_624 : span (Z_B 7) 12 624 = true := by decide +kernel
theorem h_B_7_636 : span (Z_B 7) 12 636 = true := by decide +kernel
theorem h_B_7_648 : span (Z_B 7) 12 648 = true := by decide +kernel
theorem h_B_7_660 : span (Z_B 7) 12 660 = true := by decide +kernel
theorem h_B_7_672 : span (Z_B 7) 12 672 = true := by decide +kernel
theorem h_B_7_684 : span (Z_B 7) 12 684 = true := by decide +kernel
theorem h_B_7_696 : span (Z_B 7) 12 696 = true := by decide +kernel
theorem h_B_7_708 : span (Z_B 7) 12 708 = true := by decide +kernel
theorem h_B_7_720 : span (Z_B 7) 12 720 = true := by decide +kernel
theorem h_B_7_732 : span (Z_B 7) 12 732 = true := by decide +kernel
theorem h_B_7_744 : span (Z_B 7) 12 744 = true := by decide +kernel
theorem h_B_7_756 : span (Z_B 7) 12 756 = true := by decide +kernel
theorem h_B_7_768 : span (Z_B 7) 12 768 = true := by decide +kernel
theorem h_B_7_780 : span (Z_B 7) 12 780 = true := by decide +kernel
theorem h_B_7_792 : span (Z_B 7) 12 792 = true := by decide +kernel
theorem h_B_7_804 : span (Z_B 7) 12 804 = true := by decide +kernel
theorem h_B_7_816 : span (Z_B 7) 12 816 = true := by decide +kernel
theorem h_B_7_828 : span (Z_B 7) 12 828 = true := by decide +kernel
theorem h_B_7_840 : span (Z_B 7) 12 840 = true := by decide +kernel
theorem h_B_7_852 : span (Z_B 7) 12 852 = true := by decide +kernel
theorem h_B_7_864 : span (Z_B 7) 12 864 = true := by decide +kernel
theorem h_B_7_876 : span (Z_B 7) 12 876 = true := by decide +kernel
theorem h_B_7_888 : span (Z_B 7) 12 888 = true := by decide +kernel
theorem h_B_7_900 : span (Z_B 7) 12 900 = true := by decide +kernel
theorem h_B_7_912 : span (Z_B 7) 12 912 = true := by decide +kernel
theorem h_B_7_924 : span (Z_B 7) 12 924 = true := by decide +kernel
theorem h_B_7_936 : span (Z_B 7) 12 936 = true := by decide +kernel
theorem h_B_7_948 : span (Z_B 7) 12 948 = true := by decide +kernel
theorem h_B_7_960 : span (Z_B 7) 12 960 = true := by decide +kernel
theorem h_B_7_972 : span (Z_B 7) 9 972 = true := by decide +kernel
theorem z_B_7 : span (Z_B 7) 981 0 = true := (@span_join (Z_B 7) 12 0 969 h_B_7_0 (@span_join (Z_B 7) 12 12 957 h_B_7_12 (@span_join (Z_B 7) 12 24 945 h_B_7_24 (@span_join (Z_B 7) 12 36 933 h_B_7_36 (@span_join (Z_B 7) 12 48 921 h_B_7_48 (@span_join (Z_B 7) 12 60 909 h_B_7_60 (@span_join (Z_B 7) 12 72 897 h_B_7_72 (@span_join (Z_B 7) 12 84 885 h_B_7_84 (@span_join (Z_B 7) 12 96 873 h_B_7_96 (@span_join (Z_B 7) 12 108 861 h_B_7_108 (@span_join (Z_B 7) 12 120 849 h_B_7_120 (@span_join (Z_B 7) 12 132 837 h_B_7_132 (@span_join (Z_B 7) 12 144 825 h_B_7_144 (@span_join (Z_B 7) 12 156 813 h_B_7_156 (@span_join (Z_B 7) 12 168 801 h_B_7_168 (@span_join (Z_B 7) 12 180 789 h_B_7_180 (@span_join (Z_B 7) 12 192 777 h_B_7_192 (@span_join (Z_B 7) 12 204 765 h_B_7_204 (@span_join (Z_B 7) 12 216 753 h_B_7_216 (@span_join (Z_B 7) 12 228 741 h_B_7_228 (@span_join (Z_B 7) 12 240 729 h_B_7_240 (@span_join (Z_B 7) 12 252 717 h_B_7_252 (@span_join (Z_B 7) 12 264 705 h_B_7_264 (@span_join (Z_B 7) 12 276 693 h_B_7_276 (@span_join (Z_B 7) 12 288 681 h_B_7_288 (@span_join (Z_B 7) 12 300 669 h_B_7_300 (@span_join (Z_B 7) 12 312 657 h_B_7_312 (@span_join (Z_B 7) 12 324 645 h_B_7_324 (@span_join (Z_B 7) 12 336 633 h_B_7_336 (@span_join (Z_B 7) 12 348 621 h_B_7_348 (@span_join (Z_B 7) 12 360 609 h_B_7_360 (@span_join (Z_B 7) 12 372 597 h_B_7_372 (@span_join (Z_B 7) 12 384 585 h_B_7_384 (@span_join (Z_B 7) 12 396 573 h_B_7_396 (@span_join (Z_B 7) 12 408 561 h_B_7_408 (@span_join (Z_B 7) 12 420 549 h_B_7_420 (@span_join (Z_B 7) 12 432 537 h_B_7_432 (@span_join (Z_B 7) 12 444 525 h_B_7_444 (@span_join (Z_B 7) 12 456 513 h_B_7_456 (@span_join (Z_B 7) 12 468 501 h_B_7_468 (@span_join (Z_B 7) 12 480 489 h_B_7_480 (@span_join (Z_B 7) 12 492 477 h_B_7_492 (@span_join (Z_B 7) 12 504 465 h_B_7_504 (@span_join (Z_B 7) 12 516 453 h_B_7_516 (@span_join (Z_B 7) 12 528 441 h_B_7_528 (@span_join (Z_B 7) 12 540 429 h_B_7_540 (@span_join (Z_B 7) 12 552 417 h_B_7_552 (@span_join (Z_B 7) 12 564 405 h_B_7_564 (@span_join (Z_B 7) 12 576 393 h_B_7_576 (@span_join (Z_B 7) 12 588 381 h_B_7_588 (@span_join (Z_B 7) 12 600 369 h_B_7_600 (@span_join (Z_B 7) 12 612 357 h_B_7_612 (@span_join (Z_B 7) 12 624 345 h_B_7_624 (@span_join (Z_B 7) 12 636 333 h_B_7_636 (@span_join (Z_B 7) 12 648 321 h_B_7_648 (@span_join (Z_B 7) 12 660 309 h_B_7_660 (@span_join (Z_B 7) 12 672 297 h_B_7_672 (@span_join (Z_B 7) 12 684 285 h_B_7_684 (@span_join (Z_B 7) 12 696 273 h_B_7_696 (@span_join (Z_B 7) 12 708 261 h_B_7_708 (@span_join (Z_B 7) 12 720 249 h_B_7_720 (@span_join (Z_B 7) 12 732 237 h_B_7_732 (@span_join (Z_B 7) 12 744 225 h_B_7_744 (@span_join (Z_B 7) 12 756 213 h_B_7_756 (@span_join (Z_B 7) 12 768 201 h_B_7_768 (@span_join (Z_B 7) 12 780 189 h_B_7_780 (@span_join (Z_B 7) 12 792 177 h_B_7_792 (@span_join (Z_B 7) 12 804 165 h_B_7_804 (@span_join (Z_B 7) 12 816 153 h_B_7_816 (@span_join (Z_B 7) 12 828 141 h_B_7_828 (@span_join (Z_B 7) 12 840 129 h_B_7_840 (@span_join (Z_B 7) 12 852 117 h_B_7_852 (@span_join (Z_B 7) 12 864 105 h_B_7_864 (@span_join (Z_B 7) 12 876 93 h_B_7_876 (@span_join (Z_B 7) 12 888 81 h_B_7_888 (@span_join (Z_B 7) 12 900 69 h_B_7_900 (@span_join (Z_B 7) 12 912 57 h_B_7_912 (@span_join (Z_B 7) 12 924 45 h_B_7_924 (@span_join (Z_B 7) 12 936 33 h_B_7_936 (@span_join (Z_B 7) 12 948 21 h_B_7_948 (@span_join (Z_B 7) 12 960 9 h_B_7_960 h_B_7_972)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_8_0 : span (Z_B 8) 12 0 = true := by decide +kernel
theorem h_B_8_12 : span (Z_B 8) 12 12 = true := by decide +kernel
theorem h_B_8_24 : span (Z_B 8) 12 24 = true := by decide +kernel
theorem h_B_8_36 : span (Z_B 8) 12 36 = true := by decide +kernel
theorem h_B_8_48 : span (Z_B 8) 5 48 = true := by decide +kernel
theorem z_B_8 : span (Z_B 8) 53 0 = true := (@span_join (Z_B 8) 12 0 41 h_B_8_0 (@span_join (Z_B 8) 12 12 29 h_B_8_12 (@span_join (Z_B 8) 12 24 17 h_B_8_24 (@span_join (Z_B 8) 12 36 5 h_B_8_36 h_B_8_48))))
theorem h_B_9_0 : span (Z_B 9) 1 0 = true := by decide +kernel
theorem z_B_9 : span (Z_B 9) 1 0 = true := h_B_9_0
theorem base_B : ∀ s : ℕ, HasCircuitSize 6 f_B s → 10 ≤ s := by
  refine prove_base 6 92 9 f_B rows_B xs_B pool_B NN_B HT_B PT_B
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (7 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_B_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_B_9 i (Nat.zero_le i) hi
    )

end Leaf927

def tableFn (a : Nat) (x : Fin 6 → Bool) : Bool := a.testBit (tableIndex x)

def assignment (a : Nat) (i : Fin 6) : Bool := a.testBit i.val

lemma vectorSix (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i
  fin_cases i <;> rfl

lemma equalSix {f g : BFn 6}
    (h : ∀ a b c d e v : Bool, f ![a, b, c, d, e, v] = g ![a, b, c, d, e, v]) : f = g := by
  funext x
  rw [vectorSix x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

lemma lo_0 (t : Nat) (h : HasCircuitSize 6 (tableFn 16909548206900166784) t) : 10 ≤ t := by
  let r : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  have eq : (fun x : Fin 6 → Bool => tableFn 16909548206900166784 (x ∘ r)) = (fun x : Fin 6 → Bool => (16909548206900166784 : ℕ).testBit (tableIndex x)) := by decide +kernel
  have mapped := yn r (tableFn 16909548206900166784) t h
  rw [eq] at mapped
  exact Leaf927.base_B t mapped

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [0, 4]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [13, 14]⟩], 15⟩

lemma upper : HasCircuitSize 6 (tableFn 16909548206900166784) 10 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = (tableFn 16909548206900166784) :=
    equalSix (by decide)
  exact congrFun eq

end PEqualNP.Outside.V_meta_77215__k10

theorem PEqualNP.Outside.V_meta_77215__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206900166784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206900166784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77215__k10.upper, PEqualNP.Outside.V_meta_77215__k10.lo_0⟩
