import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77965__k10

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

def f_B : BFn 6 := fun x => (16909548206933721088 : ℕ).testBit (tableIndex x)
def rows_B : List ℕ := [20, 12, 42, 7, 11, 42, 19, 37, 17, 54, 37, 58, 60, 17, 38, 7, 45, 11, 7, 48, 41, 58, 26, 19, 35, 45, 11, 6, 35, 45, 60, 10, 9, 54, 58, 60, 7, 28, 7, 35, 22, 17, 13, 45, 54, 13, 54, 13, 13, 19, 19, 41, 54, 60, 60, 11, 24, 38, 42, 54, 58, 1, 1, 1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 8, 10, 11, 12, 19, 19, 19, 22, 26, 28, 28, 28, 33, 35, 35, 37, 45, 45, 58, 60, 21, 14, 46, 15, 27, 43, 51, 53, 21, 62, 39, 25, 62, 25, 39, 39, 49, 14, 21, 49, 43, 62, 27, 49, 43, 61, 43, 14, 51, 14, 49, 14, 25, 14, 14, 61, 23, 14, 14, 39, 21, 49, 15, 21, 23, 25, 39, 14, 21, 21, 25, 25, 51, 29, 30, 25, 25, 14, 14, 55, 43, 21, 25, 49, 14, 39, 43, 14, 21, 21, 23, 39, 15, 39, 14, 15, 15, 15, 14, 23, 27, 14, 14, 21, 25, 30, 49, 14, 49, 21, 39, 43, 49, 14]
def pool_B : List ℕ := [0x202000c5e17c69, 0x1580800c681786e, 0x600400c6817c63, 0x202a0106917c5e, 0x7c1b020691785f, 0x8140946917c63, 0x5008010631a46e, 0x60030106317c68, 0x81b060631a05f, 0x60030206e17868, 0x202a00c5e18469, 0x20450606e1a05e, 0x381f060631a05f, 0x38070945e17c68, 0x600800c681786e, 0x8180386817c63, 0x1580800c682086e, 0x600400c6818463, 0x202a010691845e, 0x1c0800c681786e, 0x38180086317c68, 0x20450106217c5e, 0x20450106917c5e, 0x202000c8217c69, 0x80586917c5e, 0xe0080a05e17c69, 0x1580600c681786e, 0x1580000c681786e, 0x15838010631a46e, 0x50080606e18c69, 0x1c080606e1a05e, 0x201f06c5e17c69, 0x201b07c6917c5e, 0x600807c631a46e]
def xs_B : List ℕ := [0x7d66efdbe6fdfe655f77b7e4fc1d0e6e08faed13797a5d8, 0xb29fff3c794353daf5cb59f9187db071e9651d69de6ca7c, 0x9abbffecb98f77faa89b5e3ee3a23f80a71fd7a6a05d68b, 0xa2ddf4355fb291bebdc8e8fbc3c3c0015e9ac2de6731836, 0x4de601c3a7fcec654bb4ef4703fc0001976532e40e83b41, 0x75000a1a60410a215ee75b93fc000001e78588e73395ea4]
def NN_B : ℕ → ℕ
  | 4 => 7
  | 5 => 87
  | 6 => 810
  | 7 => 870
  | 8 => 51
  | 9 => 1
  | _ => 0
def HT_B : ℕ → ℕ
  | 4 => 0xccd1cb9ba759aece80ad410a38433c152cf8ebb31dae76270d863e06
  | 5 => 0xfcd33cd5f7d550bff76b88def51cc8edf476c784f4623231f2c94557ef5dfb35eba6a372eab2e740df43783ad6ec962ed29c7ef0d1586521d09034d5cd29b14fc1c1f4c8bc354b2abab37c5fb50cba55b29b022eb09b66dfb087cdfcad2a053ea58aaf0da1c248b79a6bc7009a405eab9900cad89776ec8496a6ada295ee046092ddc17f8e0eb39b8757d4e2872a256184ebc76983425b767ecde4e87ea274437bdc8ef07916e907727a468468c13b5b63d67d61610fb9a45af018f15a38f37f5a02ae4b553b754d4be5183e47e547b64677964e443938564010d3e73f52e3793cc9d59b3a03023a38c90e2833cb221233564087317f8539314cf4e82f51d84b2f0e96f02d2d01602be56c2d263d324c24be1d8b22350fad201127d61dd00e2f1d15cc431b39498d15cf090115a21efc13ea565213b7eef21356947611fbc9d8114d48d70f0eeadf0987607305790480041c32a5033aa688009ed064
  | 6 => 0xffff4eb8ffb55735ff8a6c00ff11cecbff02f941fe47704bfe18b7d0fddf5669fdc5ccf0fdb61b2afda909b8fd885ff8fd3d2209fd1ca75afccdb3f6fcb3735dfca3f1b3fc77294afbe4e3effbcdc587fbac2e94fba2e2f0fb4f36dbfb0328b9fade6cd0fabd193afa5edaeafa29dde6fa1717d1f9f29fa7f9a36273f9957751f96f16ddf95f9533f947073ff93e111af8fd610af8e8cbb7f8bbf2e5f7ea7e05f7571959f74fdeddf724fb49f68c5263f627f546f602aabff5ca83f8f4fe4b82f442ae7df40e93bdf3e494bbf3935713f33a2b55f32eb4eaf3049ea5f2a54bb9f29cb551f26a8995f146f3bff1281918f04e891bf02d3cf8effb9051ef581c9aeee9bb20ee6dbcd7edb9355fecff166aecabd310eb12a5bcea9e9ffaea147634e9bab9eae9a25639e8e98111e674218ae58d45a5e52b9f61e4e96d21e46ad5ebe330a413e303ba0ee2ded5e7e26fb94ee23eb38be22c77f3e195674ae18cf8b2e16cf19be159b4b4e1140b3ee0eb2076e06043c8e047852ddfec4793dfe94b10dfbf5d8edf759edfdf034d30deaee3e9de01b8bcdde071bbdc7085f1dc2de423dba43577db94b3cddb732fb4db6a8769dab476b4da60b593da1f9c9fd9e9b1bed9b6d8f0d95b134fd957a926d94cd97ad92c2971d91ceb25d8dba64ad86a6879d837c959d7f82eb7d7254f38d6144daad359b71bd34b92ecd3461e69d32f08d9d2e62347d2329ec2d17dcdb7d1610334d0edef32d0d9e434d07b78ced06a4e10d0551243d040b078d02cb5cdcfdeb286cfbecbbbcfa44608cf0a32e3ce397137ce07fdb4ce006b76cdfd7aa9cda515c9cccbd4ebccac26ffcbefd884cbed8e33cba90276cb8173b8cb7df2c2cb769586cb510ae1cb4508b5cb19fe31cabc0ef6ca748283ca601e89ca5479aeca42d1a2ca2b2256c9d3cad1c8ecea04c8bfffffc88bcdb3c8099abbc7f259e3c7083755c7032878c6f4d55cc6e6c5d6c6d5cff5c68f6e51c6747579c66a1267c519aadbc519125fc4f7fa9ac4b67764c4a1dfabc46b29dac45ff0f3c30d27f3c2b77b61c27e6404c25c44b3c22ccbe2c221662dc1e71748c1d8629bc1d59b77c1c323c3c13fa4d1c0f3a8a6c0d7e2a8c0bbe4b0c0adcfbbbfbe6d95bf5705debf496111bf3a15e5bf3a0784bf0d576bbee44646bebc331dbe94061bbe69099cbd9fa603bce9954ebcbf964cbc8d2be2bbf1f22cbbebf78abbc79f94bb61480bbb401938baedb2c7ba4ecdeab9a538ceb97b39ccb965834ab91cf985b9083e89b902645ab896e583b88b8207b7b1b63ab78d355eb7620a76b73a13a8b7219bb4b6c8dfdeb68260f5b658878bb5e3733ab5c3e209b54bbb70b530777bb5220065b50e6782b3bcb167b3a4a8cdb2a26c31b263b1e6b236e083b21403a9b1c4a589b0f2fc54afd5a5b1afbf1faaaef07872aeea5c74adf3aa5dad5a368dacf12d90ac4f1a89ac3f2c1cabb54c65ab960bf9ab5ce724ab4908c0ab1bd895ab14642daa8969e6aa7e503caa47f32caa27787daa114893a91be470a8c48ceba875049da83aa9f5a8315d3fa801f65ea794a88ca75f001ca73c5c4ca70396aca679e800a6703d3ea66a6656a648e23da636a6a5a5ae4204a570ff67a55ac9e1a4f54f28a4cc5eb3a4c538aca49a52d1a491634da48aeb0fa464147da44c22f0a3eadb53a3d0e646a3a86d6aa30d7be2a2e23edca27bdc3da25d6005a20dc4f8a1c248b7a192884ea18c2478a0c924b5a05bf80d9fee69e99ef260869ec6f8319ec4847a9d87645e9d6542019bfd860a9be62d409bb685519bb058669b9c02219b11f04e9a985ff99a7995099a70e4649a387d0699abdfa7991ec63f99104ec698503b7b984191b99832818c97f900a396c58b0d9616e30b9556d27e952a2c379526fc5494f81de4946cdb4593bbb66e93af03e893696d61931970f392e89e5c92954d21928cc6b09284ebfe92046461910973559049f5e890369acf8e646e318d4526b58cf945408cf718b68cca2eb18c6b73568c6183128bde6e688bd243008bb0bee78b5e02768b5adbf18b3583348b1266078adffea78a7ea42b8a5d2bd28a2d155e89a366b28996e6418993e508898b0dda897260ef8970a9108938b5468875588c8836edef8832076f881ecdda87bf47d786c1aa13865289c18636fa9485457e6d84927e9f847aeb5783c89c4783ae15dd8361349083547e6e833b484b83290dc9822ef46d81fbac5181668398809a875280632876804792577fad1ded7e5774ef7e07d4577db818257d0c930c7c85e3a27c2d67b77b858e6f7b44425a7b23ca8d7ac19a217a9fa71a7a3f900679ef09bf78f345d0781deda8781a96d177c6e019778bf118775b4a9a772638d07706ab927700e00a75229423751130ea74fda62174fd2b0674ba0a987419864173fbe99573f196f9739a3f7472d381f472320b5b71719ccf716a9fa070d5ea7c7097cf337005394a6ff9a5966ff3ad636f6715d66f532c326e9398986de983e16de344736d8d03e06d2aa25d6d2724816d1f2d0e6d007a896c8c35b56c61d7016c44d8a76c2986bd6b9ed73e6b294f316b007b8e6aeab5be6ae8c6896ac287f96a67260969fdeabe69eb28c569e2f56369e2c80169e2763369cf158868c9113a6898d9ce68776db0685d16e767b5b9d267b4410767b29c1c67a46a096722c9896711d44966ebad1866b009f1668ab34266860aef6670546d6596532a6545d25c64c1eac2649806816483d909645cdc9563d05bc0636d2f2162ceb32c62bbebc362746fb6623b489e61f9c7d061ab7563610fb9a460ac1f04608d92aa6047e6466036f8b5603611be5ffce7d25fd943cc5fd304bb5ebf8d055ebb30705e6dc10c5d75b6d55d56f2435d2ebcc35d2524275b7dcc035b704eb25b2467975acde9125a6507b059906934595973a35923c8a55907003659021c1e58b3d79658a0dd1c582bf2325826a9b8574a6d00571b15ab57040e4b56c3be26566a9a7b55d0ff1f554df8c2553c84a35513782854cef2805497fa28548aa9e2540e67cf54055b8452c51b9c52909488528e87ee52266ff051f8282351c9b3ab51acb5515185688b513b226c506bb1c4506905a04f8b55b34f6e57594f6831284f258fd94e92d3564d6615aa4d022bc74ce14a344c629b214c5389c24c4cf7764c3c36214c17e69b4be5183e4afe2fd44a1005ac49d988a349c3871949af89a1494fad1f49276ff648bfd1dc480ec9a447b8448f47b60dc146b2cb7c469c6da24660ee2b45f831de4503f2bd4451c10943d97cff4371f7cb4289038e4261a3a141e4af2241357079412c94a340ea89ea40c2a3a1403c691e3ff3d9683fdbe19b3fd358aa3f8fbd213f624c673e899bc03d8d0d213d1da97b3c97851b3ba15cdd3b3f6f263a86da043a6110cc39a6183d3976447938faea2e3899ebf337cef2ac37b42894378980dd3737e68136ced322368aac4a35eace8735b26ca2353cd8923534a34b34f2289834d00dd234c8969234c122d5348227943462207d33d871d133c8f027338d44ff336ed6b5336d8fc0335d5ae43347cc4c3343054c32b2ad743291afda31f87c1231c0554b31b39ae631a412cb3185bc7a306c05b33029da783008ba4c2fc208ef2f65b4d32f53df9a2f1e4cda2efa6ff82e7154bb2d5eda9a2d208f362c4b5af32be56c2d2be4731a2bd0d52c2bbfe8842b8c41d82b7b9d742b64618c2b2cf83b2ae415b02a6bcf6729c311e829851e4e2968943b2950010e2944b7112855cab928271b8227c9804b279a8e96273fdba0266ed897262437bb25fe16f325b117302598278c258b22532560526f24f799cb24f5286d24661bbd24563216245214f8242414de2421955f23fa5779233e748b233356ad22b93bd321c6f059218281e82119efca209dac92205a11a3201127d61fb691481f3bcca51f2c3d251e56b7f81dcf40f91d82ca051d7409071d46f7b81cb962a31c881dc51be422441bdf1c631b80fc951b6f594e1b426f491b3eb8291aa4b53c1a5d095f1a55a2871a28b8821946b35519220ca81919a31d18c5378e1870efd8187044831866574417cc511017970e8d176058bc16f8bed416ed992416e9951916d9e6ab16b7462e1686d996160256d515e0e96a15d3e25d1539eaab1521fac414c2a46c14c17cc414af3b2c142d9aac13d931651395846512e0c03511d97528119ad36d11686e65115e387e114d48d7112b53081108feeb10e37a1e10cc3e361094d4e51031b84a0f7bb85d0f2263400f0eeadf0f0df1cc0e9efc3e0e5676ed0e1ba3580e0df9f90de31e510dd3797d0d56d4870c4f9cb40c2b550c0bc03c730b84d3a40b5846c00a6b1cdd0a31499a09cdf86709bc82f208c719e608a2cc2b08a1f852087afbde08595655078f9a6f068b50b0066a91e6063f20b105f8ab0c05ecf27f05b062870536c355052569ea04819f06047bcac6045d73f303f9709d03ef22ce03e82b3603756b9e0369811a025f33660258c9e5023340a80222daeb01f373cd01d6747b01b63a2601919641015020ca00f8c945007caef0
  | 7 => 0xffca2e33ff6ad879ff02f941fec27247feb0776cfe9f94e7fe94292afe79392dfd9042b6fd8b758afc7fe7ecfb9e0249fb2d18e5fac075acfab80b4efaa81433fa47190af9b872d6f9acf605f947073ff93ed0e2f93b8b6cf7e8bc65f77c192cf728d3d0f6689985f666b398f65f6220f602aabff5b765cbf5029025f4d522a1f3e36a4af3810da6f2f139adf2d81344f273094bf1679fbbf0f34c4bf0aaee24f07bf21ef03b8a7ef01e90f8eff7cde3efe5d88def5bc2c1eeb8b773ee7d446fee370c4eeda4bb07eda186aced92ab6eed64791aed518681ec9aa1d4ec535787ec25b5d6ebdaccd2eb31977ceb23f94aeacfa02cea70d15cea14f98fea0844ffe9a25639e97006a7e892af55e82b68f1e8139b9de7e67795e7800180e721b54be6d93730e6b45b8be6a60c1ae5bea02de59aa4c4e4ffe9e0e4b51395e4288a3ee3d79833e389e6b6e347bb7be2a29520e23c2ddde2288b43e1f9fd18e18cf8b2e125fa73e0b4b15de0a9b61fe07cbb9de0726816e03e7039dff34549df693bf6df034d30dee74f19dec767e6deaee3e9de8cee1ade704b44de2c6778dce181afdcd0cf4edcc59f85dc7ec83ddc7c37a4dc7085f1dbabe8bedb7d3e6adb73abbcdb70aa06db6a8769db48919adb3f1feada1ddaffd9b137c6d92c2971d8f293e2d89db81fd838e1ead837c959d7fa1249d7f15fa2d7e050a1d7d22c72d744a144d7254f38d6fb1470d6c8e221d6039364d60191f6d5f56290d5e34025d4dbabc9d4a827e5d4a062ebd3f2d3ebd32f08d9d311fd99d2bf36e4d24c774cd1f5f8c7d1d5cc8cd18d9280d18a3245d17c7c41d1610334d150bde0d132c085d12420c5d08bd5f4d070eea3cfcda119cfcba23bcf4f3488cf17d538ce4d77fcce0c6160cdfa8bffccac26ffcc99657dcc8991f5cbe04b35cbd378b8cbc868d2cbbc2e07cb89c1fecb84bb59cb2d6b39cb0aa4cfca8d3958ca4b33fdca2f38c1ca1cf03fca169fd7ca053c20c9a86c82c99066e8c932094ac90dc9abc8f1c360c8bf8aefc88bcdb3c83bb08ec7f259e3c7e0856fc7de9247c7c6484fc79067edc78b78fdc75208f0c6b36568c68dd71dc649bd49c5c96d2bc55209f5c52cd68fc5237bcac4fd0893c4f7562bc48e255fc46b29dac44f7925c449340bc4471c7dc3dd9f64c391cd69c30d27f3c2f18ec1c2528d7ac22ccbe2c16e6e6fc139845bc135ddbbc124e870c113c568c0cb2396c0a0f18ec080bd29bfe45b56bfccdcf9bfb2cc0cbf388198bee44646bed65037bed56770be69099cbe27a168bdb12900bd9fa603bd88fde0bd7db034bce2ed94bc75330abc61c50fbbbfd955bb61480bbb4b1ccfbb0b0a30ba785f69ba6e0084ba5432c1ba133110b9426722b90cbed7b8d6cb31b8ce438ab83a2ba3b7d96723b7b453f6b75dd571b71019dbb70d03d1b6fb685fb65c23f0b575f5feb51f7779b51b55d7b4f4557eb4d41b29b4af7744b48aacc1b445b930b370f5fab361b107b2da1698b294a47bb202bfb3b1ef6ad6b1e2855eb1df7c69b1aee9b9b1236017b109a6b5b0d5b40fb0c6eac0b0c5c5a2b09547e3b07961d3b0417ffaafeb94feafbf1faaafb8b5c6afa1beb5aeca0f9caeb624f6aeb5c7beae75a655ae56e9ebae089752ada246abad47beeead10976eacd7e611ac888fe4abf0a647ab481a9fab4293e1ab4258d1ab3149d5aaae62a2aa9ca45caa34db8aa9fb66e9a9f60209a982cac0a96ab9d5a8eaae03a7fe8bc5a7b7a411a751ea2da70396aca6e8d45fa6e7b1d6a68cc51aa67c3b17a679e800a66a6656a648e23da6465c8fa4f54f28a4f38d88a4dddc3fa486ea4fa3736aa8a3378e52a3309263a30d7be2a2c5ef32a2811b0ea1ffcee9a18b9ddfa1428dcfa12d37e3a0b81b2ea0ac06cb9fc9b4189f7dda6e9e991e499e749b819dfe1d6e9dfb89c09de8561d9db6ad5a9d96e84c9d5205119d472c4d9d4143cd9cc82b3f9c6345099c363d899b8ebffe9b6b9c889b53646f9a9d7c919a7250da9a24e7119a0dc21699d04ccb99ad95da99a80243998362ae994ffc5698aa919d9857f5899843b912983c689f976f37e29716c66396c9659696c58b0d96b16605969e2616968b3cc195e61fbd9563bb7594f750ae94d8686b94d08f6e9431ec469402aeae9236a4509041b2d28fd2bb1c8f322ed78ec8ce9e8ead81c08e6bd7838e677ff28e4efe108d66686f8d153f538cf718b68cccdbc28cca2eb18cb9c6d78cb8a0f58c758a2e8c6e58538bae39398b76a4178a7b68df8a5b6a328a4330408a0e342189eec6f989b9b9ec89881a4289744475896fdb418953d7d188db47528875588c885362bd881d0c3a881b2c8a87bf47d787b06901877608d586c1aa13869ce95a867798238645eb638636fa9485fc9ecd8543b30d852f570584e5b71884917eb3847aeb578377ac698372f34b8361349082af08f782a75920823bad4b80f69ca8804582508032c5247fca08077fae34e37e3d97727e0883ad7d0c930c7cfce09c7cd8723c7ca76f747c4bf78b7bf626ce7bcb07537b73d84c7b69239a7b50a6e87b44425a7b1732837aea95687a9df66e7a6fc1b679d9f98d79b0b5a079a92da979a0c733799c39e27994e1d579843fa779079b0b78fe843078de49db78b9a5f6788d478c7882831b77ec0a0f77c6e019770aefed766c5920765c6ab37640aa6c75f139267599f5e37563917574fd2b0674d1197274803f1c73f5c3b073f196f973cbb0c3739a3f7473323cf3732d542d72d43e4e72a0cad67274e6e6721f34f572139d667202274e718a5e127187140f71787cc27151eda070e8708770a0cbdb709dd50b6f9e3b0b6f8715146f6715d66f1d7de96ecf41ae6ea47cc26e8484446e0d40db6dbb3f676c61d7016c44d8a76c3f0b386c3ada8d6ba9630f6b9ed73e6b7ce16f6aab8fb76a24295669eb4f3069a8ecac6980042d690a728f68b79a0b686d31bf66e29ed166dd365166b009f166860aef660793d96596532a6595cc916583aec46531e4b164d475d164bd923b645b80bd6341c9f662f386b962ceb32c62404ee662083d7c6173d89f6132a97660c4b7e4608ca06d607f0f2d606e395f6001f0ee5fab011d5f6cfb915f5d0d245f5482985f1d7fb15e4626855e40b1355d627bbd5d25063f5d03783f5cbddb225c07c88d5bd5f4ef5b3cb9a55b1fd7665a5d8ff15a38f61c59e0a9bf59a5abd158b25c1758a177ba5891894d588ee06f588bf50a583c1af85814d72f57fa98245771b89956b9ca4a564ef56d55fdbd0055847ec0547b6c525454538f540e67cf53ea696c53cfc4db5386bc24530bfe4c530665f752d896c05259d76351ecaf305188c54d51013ab05085da81507fb8e05065dd69503532385020c6635010d7f64f6831284f5ba5de4e4d5ef24d625f324c3ca7474c3c36214c1b25974bc8a5934b2307284a81c6d547ca51834784ff6f477d21fd474b47614731212d466b48a84658dd1445fad14f459a844e4573a8f744dd68974459f230444e8f48443bebfa44219a644411172143d436b942bdf9c842953c694261a3a1425f413841a44301415d84ac40f21a1040272a513f8fbd213f81e74d3f59554a3f4175733f1ae4b83f0d738a3ecc3ab73eb102af3e3dd9683e2b38323e19282c3da3f7a23d5b40ad3c15c8593c101a633bb852e33b87de373b6599aa3b410ac63b3e55e13aee9ef73a6215a03a3da0b03a16e42d39c3721839592cf6394e95f93937a18538eb337d386216a5380c879837aa4277378c45e437860c00375f85d5374e96fe371db920367f1598364ccd5b35d6b09535ca2ac5353cd892351dba2534c3828834be9d2734b073fe341b295533d73e9533b53b9c33a7cfb633a4e660336bce203364b5d5335d5ae433339f1b32ff2ae732957598329356ac32018d2331f87c1231ebab4031e574203185bc7a3176dda430f95ba630d793f330d1f4793084329e306c05b32fe851d12f38e86d2f33c83a2ea117a02e86e0df2e7918522e7154bb2e6aad012e2aeb042e0bb7d42df61b062db8150f2d9f91142d5d710e2d115ee12ce4fea72cdc643f2c9c6c3b2c1ccb872be56c2d2b2cf83b2af5721d2aa6a0af2a5e8a9e29825bc6295c4747293c136328d86f07288602ae282f8429281b872927fa3f7427c83cee2719ca9d26fdb56b264863b32646d26826126c2e2541a62e24eb27a9248880a824661bbd23c2662b23772a4323673bd62317869e2286f08c2255da7f2166f69b2150035220aae4e8204e46c6203d0e16201e5b9120104a901fd37bf21f7fb8091f2a06181e229a1b1e1e5c961dbcfcd11dae49491da8a62e1da03ca31d1bcbc61cca534e1c7456e91c4c02c71be6f2421b8c24371ac7b0c11aa6f8e61a2e13661a2a1a7019df611119b4311a19a8944a1952d7ba18b4343217cd956f17a1ba11179973c2178354411752d8bf16ed992416cba355165047ef15d3e25d15bcd55e15b1ec8e14b9487214b851d014af3b2c1460fa4b142d9aac13bbf3a51395846512f0e5c312a23cde11d9117810d6363a108985d810578ef90f49ce730f464a390f4348810ef91d200e74fa480e42489f0e38b6e70debca1a0dc6fe9d0d34f3c10d2891d80ca4a2cc0c01edb90bf99c520bc03c730bb0405d0b7a48d80b50b2d40b0d8da10ab6b4530a7f44920a36fc0d09f09741098f731b093beae008df396d08df06ed08cf18800875bc54086fa402086ec4bc07e8751b07cfb5960776c4c8077205a207568a73073ae81207233c8c0720464306eb7ae206e5ccec06a0a8f50690ba88063cd3ac0536c35504a4189b0491e2c20436c77c03495a0a0311717303087df102f2db850278d0ba025384ca022fa343014c7ee6013e2f750083f6b20057b8b50032c81f
  | 8 => 0xf947073ff602aabfec25b5d6eb23f94ae892af55e721b54be4b51395e4288a3ee389e6b6e2288b43e125fa73df034d30dbabe8bed837c959d5e34025d24c774cd1f5f8c7cb2d6b39c48e255fb90cbed7b6fb685fb445b930b1aee9b9a751ea2da6465c8fa486ea4fa3736aa8a30d7be29f7dda6e8875588c885362bd8636fa948543b30d7fca08077cd8723c7b17328378de49db74d1197272d43e4e7151eda0583c1af84e4d5ef2477d21fd43d436b9367f15983185bc7a306c05b326126c2e23772a4323673bd61f2a0618
  | 9 => 0xa30d7be2
  | _ => 0
def PT_B : ℕ → ℕ
  | 4 => 0xc3130026214001a214001e23500192240011224000d214
  | 5 => 0xed21400e221400ba340000e2140032104026023001cab5101fa22500a12140265203009820301371000199215005d30200f310000f3a0400f3102016e24501ca2210150214023f23500ba330006b332012f215017b730009b101006a202006b35100c420501ca20400e22150070101007520400a121501c1235003b10200321020278223018121500ab23200a0232009820400832230064225000a2150005210002d225000e21500f3a02001c215001e33002b7340003b103003210300f310100e124600e133100a121301a7214019921400f3a0301f0321003b73000b6215003273000aa214000121002b7350008d235008d321003f30102a522501342230150213005d235005c215005723100ba350012f2140070620003b0000032000002d224003b100001f21500321000013215
  | 6 => 0x16220500fa206029534000f130400413020097206001320500e82060009360009c602000524101df3600105b15008eb05008f500001c2150184216034a204000d21000853010000236027f20400a420401d6340026c360002420400343600164a4100461040313221001f2040044103000e2040177215000a20101057010042104028160300e53400192216004410401e9b5102e57300362306012a205000e20101013600152104002d62301501050152a150015361026e204024b331010135002b12040202306029320600bb214002d10300ac71000b5205018b10000df206002d1040218232000f62401f110502132360281a42000f104021b30601f11010089203020c3010363a03016820400d13600084213029a73000ea232001c214008a2060227a140164102029173002e720600b6302011ba1500f2205008f5030145226016220600e920400dd2320261310000e20300f2206000233201c71050281100010a10501bc105008eb040227103011c215015010101c71010105105008f5010130216006222401c010301d6350008fe30028e20601bc101033820600d830503512040001321029822100522100009330008fe1002e721600d2203024b32101fa20600cd2040196214000c210024b23000bb21601d4203018e225008fe430114360013721001942040041223016820501c820501882140024206018421500f130502d110001bf214003122001f110301a420100e53500038214024d36001bb33202da615024a10100e5360017721400a420501df34001ef34000f6206017f105001c216008122101d9a1400cf20101f3203017c30101be340008ff310093316017f1010320350000e2050041204022672002da6200169215001e215008c316020f305014d221019e100003720201c0a310163105000e2060148221006f2210127206015f10500b2104008fe4101363120357350018022600b2a3500aa22101d63600164101035736001e92210163101010f34000a3105018e205015f10200f332001c7102009c1050152105028c22601b720601c0104028e20401bc102030334000a42060282226008e1040152101033230601612160147105006d203029a100015010200df20501e1306016b100013b22502bd2040140204003c340029110001972050147103022762100b136001c0a300073321012f22501f110000df204010b2130055204004b6250079a2101783260042625011023202b9340003132102ad10302ab103011c214008ff23013b21302ad1040332305016ba15010a10002ab104003821603203400294a03011b1050160316018d7230153612017d103014d3410163a14030f205012f216015fa240024203002da0500acb1000f932000e8203001632000a31000148341023521601272160040330007d206012a204005a20600c3201016b103001e216008ff21004b105024a100026936003203600003310031d210012f224010a1010042105008f10102633600044a15015f10300ed1000007205030e60300733500147a3100d9206010f35001e920400cb35000f6204011c21301d9621012033000f4214009720502d9301002d101034434000b520400022120109340020721500f93300147102003432000aca2100ed103014434001fc215018023003282050226100000f1010338205002da2101f4215000fa3502f220600e710101c0a420325100008ff410203214035733002d0210014762400fe321001b203022c103016473002de303000d215004b101010aa15029e20500062100101340023c35002e4204002b216022c10401ea21400b210500062150053212004210101bd204011b102000d21202b936000ac105002321600a910500ad30100b210300062120363a05010a10200a9101010f3600363100001d2020197206022310002e8360003320600b3303008e10501db10002e83500363a04002633000eda3100e533000bc340014f2300338204014020500e7a150076204007421500593400079101008ff400137215022cb1501a810000ab205006920400ed10200791020226a2101b021500a5224019721500602240084236001d30100e71030162204008124600a9601004521001a921501d9103010e205005231300e020500f220402e0306007523101d910200192020081205023c340001e2140051215007021600a1204004e105006e221006d23100ed625003121000f42100146361015f0000293205006724100e02040046105016362100441050062246013e3610074214004e102005a204016e360004b10200f1306001921200132060363a020081204023c360004610200441010037225011920400a9102004210200692030201306003e2100041206008b20400d830600522130078205006022302b93500091202005a20501a81040308360002d10500482050044215002021401641000041205013c22101a810500f421500242050041236001f205003f216001121500e020601b0214000d21402ed2100039206000f10500362260034236005e3160066206004e61201a921401b9206017d104000f1000201305000f10300563160357340004661201c3602017d10201b6b050037224033f30600be7310184210016b1040275205030f20600c230500162360074216016b102014710001a8b4200ac720004ba2501402030036331030e100003134001ef3500042a250137214005d20201d9100000720400022130112226013f361030ea0400cc20400052040105000004e103008f720004b1030241210004610301cc36000062140294a05001c210004210300e92060294100002da0103282040102216008ff10014710401192060294a04018d7130163100022561500ed000008f5040223621000fa31002d1020350210003d20601a92160325101008f402003d202017420600b5203001020400eb216032510301c0100031221400e2216000f1020331340005e31500b6312019a3600099206029e2060044712005631500972040225a01002d624022710000be000007910000e8205000d216008fe400225105020031601b3b0500e22050226a15014e20602b52060223101009e203005121600d92050295360000621600ac00001be3600197204010510300043100000310008ff24033136001112060105104029320400b524101be350009c00000aa21601b360500a5216008f00000fa20401e1305002d720006f20302042050204206008e00000ed62400cc20600de204009921600be10102e420602a2350008fe2301bd20500ed10402d021500e9205008d23600ac100001d31602ea206030622500ed105003025100e710200f6205007532002c620402e4205001f20602bc21502f22040128210028e20500e7104016a360008ff3002b933002ee34001a8a21008f10002f22050078257003920500b2100007323601b432601db10101a123202d5306007962100e71000044b0201d7202019522100e8204014435000be104017d100018d22100e220402941050064226006323100b210102e8340000934000be105018a230033f305005e225013d303004e00000ce206006436001a531600b2102029410201a7223004b000002a3610056225018d646010e20600460000044000009c103004200002bc21401b3105009c10401eb350007b361004b2250049216005721301af20501af206008e102003620201f036000532310042225008a2040019204008e1030040216016123201da20500093500267225003e226024c210002d0000179203013a3300063203035b2100079104019e1050051214019ea310031221016161500441000079105024c21401ca203018b104002722601521000026241000f000018ba1500be602026c34002daa010030252001f216001d2260183105010e2040013215020f306002d10000f8215003920401506250010241008fe20017fa1500e2206018e221
  | 7 => 0x5e31000d6030027720000e6050004e3100166150014a21001b6030018604001b106001a1060001a040019a010019101000f1000000606001b103002010200181010017105002cb40001a1030006a010019102001970600181030028714000bb4000171000016106001fa2500067050000a040013e04001ea25001fb4000161030011b500031e30000e6030003a50001da150015e1000286130000a21000270500206250032e20001f103001ca15001a6060031e100025e300022760000d606000a710001750100141000031f20000cb40000f6060000704001f7100018a040018204001d1020009b200028100002db500027e400006b050007a60001c10300055030015e3000186060004503002cb300017e300007b60000d1000000601001ba350000a030011b310009a50001fb2000083060017e1300267210020b400019a260025e4000066050032e300018a3600112100004500002f10000151050014101001d6240001605002cb500012a6000054050014603001b10200131050009a2000121010016a35001a102001510100141030028703003061000191030013101000110000181040012103001710100081000019a500004e050019702001460500262260011b300022b5000111060013f300005e430008b200004e4300161020027f30000d62100271000010106000661500055000007a40002e10000155020032e05001b621000f204000f10600044050032f40000ab41001a6250010103001d1000013502000e106001f7140006b310015f15000461500147050015e540003706000e1030012b400013f150004f300000a060007a30000d106001c1000013e54001b6060015e3100237020032e0100166240015f540020b60000c1060015401001b6040032601002ea500031b050011f54001f612000d1030015e35000b1060013f5400134010015e230004e40000c102001f616002e6060013f100025f5000055010009a300015a14001fa310014a360006a3100045010025e200011330001670300036210013a140021b600012a360001703000ab600015e150021b500025f20001c621001db300008b21002db300025f400004105001fa300013e150022360002ba030005f030015102002b60300141020005f200031f1000167060011610001310200154030029b50001a6210012104002ea40000bb30000171600135000005f040010a310030a40000aa600015504000a615001b100000fa150000602002f60600135040013e34001ca040011103000ea310027e2000031010017e100003a26002db40001ca21001ba2100101040002105000ea2100011060017f30000aa300023a300002a36000da310001a310015e240010a40000f1030027500001d2150018621001da40000ca250018a420029b40000a1060013e24000e1040000105000ba1500166260019b400000a160010a300030a500005e05001f705000a102000260500006040018603000d1040015e250012b60000fa040004f20000c1030013e250017f130031b040020a6000291000015f50000b103001c204000020500041000007b3000032060006601002cb6000091000009b500025f300005e010000201000310000236050013e200027f500009102002ea30001c603002ba400011730000ca30002370600155030006a40000ba3200086060008106001da60002ba50000ab400015e50001662300154020013400000ab20001ca03000d6050006a20000810300134020007106002d1000015e210001a410020b3000236040011b4000287060019a300006b300013e210015f310007102000f2050020a500025e500015e2000146210023b01000ba60001c1020004f40000aa25000b1000031f3000267060030b60000160400167250031e200013f040030a30001fb60000a103002870500083210008706001c2030015f2300061060027e3000146040015f240030b30001b101000a6100009a260030b5000155050019a400012a4000061010013f24000e1000015f3500150000009b30001f6100010a4200051050013505002ba21001036000181020027e50000070500130000008b060009a400021b30000aa310022b30000510100091030008a3500041010015f300013e23001ca050015f100002604000f6030007a200014606000d604001ca06002b203002b6210007a5000081040003106002ba60001db60002fa040022b4000196060001204000c7020019b5000055020016605001fa600002106000870300011010005f43000b7210004502000310200071030007b500011a300001b510004f43001162600002040005f1500021030001103001c6040026b210023a61000010600063060007b400026616001110000056010019602001c2050031f050005e4100016020023b610006a1500001010004e4100054010010b3000267160013f50000b0000004f100005e450031e050005e240026a51001c206002f605000fa0500007030004e240030b4000141040004a15000f203000f704002f603000610200131030013f25000a6160005e15002ea060022b600006b200004400000e60400121050001704002c10000051020000203001aa0400041020011b600029b3000111040003a300002603000540400044040011105001a20400101050003a210030a600010a6000054000010760000a7120022101001010200045050002a350001a360004e35000bb50000e105000f10400206160019b010013e500008721000e102000e60600031030000a150001a21000a7150006b0100211010032f20000210200011040005f010004e25000a000001fa40000d1050016100000a6120008623000c1040021b40000b104000010200063050008705000ab30000ba300016b400005e250025e1000086050020a31002610000221000011a32000ba50000d70500036060002a210001a420000206000a60500016010032f05001a6030031105000bb60002110000016030011a600031f0400055040008000002f60400006050004504001fb300008613001aa06000540200017050004402000fa03000160600187030008a4000036010005e210003a40001a20600301060004e21002f1060003b500005f41000f2060005e20001a1000006b4000301020004f410019b21000070600147060026b40002f103000a101001961600307100025f100006a300006716000a104002db600013e30002c10600197160008603002d103002a106001db5000187160015f200026a500019a51001a6050006a41000f6050010b5000281060018a21002b1030006000000060300016210005f24002710500291030015e04001a1010004f2400281030002704000910400186050004f250023a01002b100002f2040031e040005505001a604001fa200010b6000062150005f450019a21000500000091050005e0400026060018a310003b4000040000010b4000237040008b4000066160028704002010000251050023b300032e400032f010005e230001706001aa210027f400005f0500081010004e2300167050024106000421500251010004e20000810200237050013f200020b50000710400241020023106002210600275020003a060005e030027f430007105000a705001b6050003000002310200221030027f15002e2060026f54000200000010000011a610000a050004e30002110600254000027e410025f3200067060011b610029b60000e6210027f10000000000211030027e450025f150030a2000066060004f050027e24002360600006210025e5400061030026b300019a31001c606000e70400181000025e310018a4100061040025f5400254010016b410026a26000fa0600201030025e3500051030005f25002810200041030013e100014a310012b5000236020005104001c6050025a140005e3500041040027f200012a310024a250025e150012b30001f6050002100001f106000e706001aa030000725001110100121000011a410010100001e1060004e150020f54001f1020002621001a2030015f04000310400101010024103000aa20001d1060004e45001e1020005f310003105000bb21000210100011020004f31001aa050006b06001c106001db4000231030026b50000e1010006a210011a31002210400067010030b20000210400011050004f45001a2050006b410000103000f604000d1010032f300000100000da210019b3000001040004f350005403000aa400020a3600211020004403
  | 8 => 0x105000010000005010000f320000f050000e540000e300000f5400004000000e350000e130000a040000e050000101000040300005040000e240000e140000e15000050300004010000e100000f300000f130000f1400005050000f3500000000000e1200001020000f1500001030000e250000e040000e340000f200000f340000f2400004020000e20000050200004050000e320000404000050000001040000a050000f040000f120000f250000f10
  | _ => 0
def Z_B (s : ℕ) := bar 94 (Sgen 94 9 xs_B PT_B) NN_B (idxGen NN_B HT_B) id pool_B s
theorem z_B_0 : span (Z_B 0) 0 0 = true := rfl
theorem z_B_1 : span (Z_B 1) 0 0 = true := rfl
theorem z_B_2 : span (Z_B 2) 0 0 = true := rfl
theorem z_B_3 : span (Z_B 3) 0 0 = true := rfl
theorem h_B_4_0 : span (Z_B 4) 7 0 = true := by decide +kernel
theorem z_B_4 : span (Z_B 4) 7 0 = true := h_B_4_0
theorem h_B_5_0 : span (Z_B 5) 12 0 = true := by decide +kernel
theorem h_B_5_12 : span (Z_B 5) 12 12 = true := by decide +kernel
theorem h_B_5_24 : span (Z_B 5) 12 24 = true := by decide +kernel
theorem h_B_5_36 : span (Z_B 5) 12 36 = true := by decide +kernel
theorem h_B_5_48 : span (Z_B 5) 12 48 = true := by decide +kernel
theorem h_B_5_60 : span (Z_B 5) 12 60 = true := by decide +kernel
theorem h_B_5_72 : span (Z_B 5) 12 72 = true := by decide +kernel
theorem h_B_5_84 : span (Z_B 5) 3 84 = true := by decide +kernel
theorem z_B_5 : span (Z_B 5) 87 0 = true := (@span_join (Z_B 5) 12 0 75 h_B_5_0 (@span_join (Z_B 5) 12 12 63 h_B_5_12 (@span_join (Z_B 5) 12 24 51 h_B_5_24 (@span_join (Z_B 5) 12 36 39 h_B_5_36 (@span_join (Z_B 5) 12 48 27 h_B_5_48 (@span_join (Z_B 5) 12 60 15 h_B_5_60 (@span_join (Z_B 5) 12 72 3 h_B_5_72 h_B_5_84)))))))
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
theorem h_B_6_804 : span (Z_B 6) 6 804 = true := by decide +kernel
theorem z_B_6 : span (Z_B 6) 810 0 = true := (@span_join (Z_B 6) 12 0 798 h_B_6_0 (@span_join (Z_B 6) 12 12 786 h_B_6_12 (@span_join (Z_B 6) 12 24 774 h_B_6_24 (@span_join (Z_B 6) 12 36 762 h_B_6_36 (@span_join (Z_B 6) 12 48 750 h_B_6_48 (@span_join (Z_B 6) 12 60 738 h_B_6_60 (@span_join (Z_B 6) 12 72 726 h_B_6_72 (@span_join (Z_B 6) 12 84 714 h_B_6_84 (@span_join (Z_B 6) 12 96 702 h_B_6_96 (@span_join (Z_B 6) 12 108 690 h_B_6_108 (@span_join (Z_B 6) 12 120 678 h_B_6_120 (@span_join (Z_B 6) 12 132 666 h_B_6_132 (@span_join (Z_B 6) 12 144 654 h_B_6_144 (@span_join (Z_B 6) 12 156 642 h_B_6_156 (@span_join (Z_B 6) 12 168 630 h_B_6_168 (@span_join (Z_B 6) 12 180 618 h_B_6_180 (@span_join (Z_B 6) 12 192 606 h_B_6_192 (@span_join (Z_B 6) 12 204 594 h_B_6_204 (@span_join (Z_B 6) 12 216 582 h_B_6_216 (@span_join (Z_B 6) 12 228 570 h_B_6_228 (@span_join (Z_B 6) 12 240 558 h_B_6_240 (@span_join (Z_B 6) 12 252 546 h_B_6_252 (@span_join (Z_B 6) 12 264 534 h_B_6_264 (@span_join (Z_B 6) 12 276 522 h_B_6_276 (@span_join (Z_B 6) 12 288 510 h_B_6_288 (@span_join (Z_B 6) 12 300 498 h_B_6_300 (@span_join (Z_B 6) 12 312 486 h_B_6_312 (@span_join (Z_B 6) 12 324 474 h_B_6_324 (@span_join (Z_B 6) 12 336 462 h_B_6_336 (@span_join (Z_B 6) 12 348 450 h_B_6_348 (@span_join (Z_B 6) 12 360 438 h_B_6_360 (@span_join (Z_B 6) 12 372 426 h_B_6_372 (@span_join (Z_B 6) 12 384 414 h_B_6_384 (@span_join (Z_B 6) 12 396 402 h_B_6_396 (@span_join (Z_B 6) 12 408 390 h_B_6_408 (@span_join (Z_B 6) 12 420 378 h_B_6_420 (@span_join (Z_B 6) 12 432 366 h_B_6_432 (@span_join (Z_B 6) 12 444 354 h_B_6_444 (@span_join (Z_B 6) 12 456 342 h_B_6_456 (@span_join (Z_B 6) 12 468 330 h_B_6_468 (@span_join (Z_B 6) 12 480 318 h_B_6_480 (@span_join (Z_B 6) 12 492 306 h_B_6_492 (@span_join (Z_B 6) 12 504 294 h_B_6_504 (@span_join (Z_B 6) 12 516 282 h_B_6_516 (@span_join (Z_B 6) 12 528 270 h_B_6_528 (@span_join (Z_B 6) 12 540 258 h_B_6_540 (@span_join (Z_B 6) 12 552 246 h_B_6_552 (@span_join (Z_B 6) 12 564 234 h_B_6_564 (@span_join (Z_B 6) 12 576 222 h_B_6_576 (@span_join (Z_B 6) 12 588 210 h_B_6_588 (@span_join (Z_B 6) 12 600 198 h_B_6_600 (@span_join (Z_B 6) 12 612 186 h_B_6_612 (@span_join (Z_B 6) 12 624 174 h_B_6_624 (@span_join (Z_B 6) 12 636 162 h_B_6_636 (@span_join (Z_B 6) 12 648 150 h_B_6_648 (@span_join (Z_B 6) 12 660 138 h_B_6_660 (@span_join (Z_B 6) 12 672 126 h_B_6_672 (@span_join (Z_B 6) 12 684 114 h_B_6_684 (@span_join (Z_B 6) 12 696 102 h_B_6_696 (@span_join (Z_B 6) 12 708 90 h_B_6_708 (@span_join (Z_B 6) 12 720 78 h_B_6_720 (@span_join (Z_B 6) 12 732 66 h_B_6_732 (@span_join (Z_B 6) 12 744 54 h_B_6_744 (@span_join (Z_B 6) 12 756 42 h_B_6_756 (@span_join (Z_B 6) 12 768 30 h_B_6_768 (@span_join (Z_B 6) 12 780 18 h_B_6_780 (@span_join (Z_B 6) 12 792 6 h_B_6_792 h_B_6_804)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
theorem h_B_7_864 : span (Z_B 7) 6 864 = true := by decide +kernel
theorem z_B_7 : span (Z_B 7) 870 0 = true := (@span_join (Z_B 7) 12 0 858 h_B_7_0 (@span_join (Z_B 7) 12 12 846 h_B_7_12 (@span_join (Z_B 7) 12 24 834 h_B_7_24 (@span_join (Z_B 7) 12 36 822 h_B_7_36 (@span_join (Z_B 7) 12 48 810 h_B_7_48 (@span_join (Z_B 7) 12 60 798 h_B_7_60 (@span_join (Z_B 7) 12 72 786 h_B_7_72 (@span_join (Z_B 7) 12 84 774 h_B_7_84 (@span_join (Z_B 7) 12 96 762 h_B_7_96 (@span_join (Z_B 7) 12 108 750 h_B_7_108 (@span_join (Z_B 7) 12 120 738 h_B_7_120 (@span_join (Z_B 7) 12 132 726 h_B_7_132 (@span_join (Z_B 7) 12 144 714 h_B_7_144 (@span_join (Z_B 7) 12 156 702 h_B_7_156 (@span_join (Z_B 7) 12 168 690 h_B_7_168 (@span_join (Z_B 7) 12 180 678 h_B_7_180 (@span_join (Z_B 7) 12 192 666 h_B_7_192 (@span_join (Z_B 7) 12 204 654 h_B_7_204 (@span_join (Z_B 7) 12 216 642 h_B_7_216 (@span_join (Z_B 7) 12 228 630 h_B_7_228 (@span_join (Z_B 7) 12 240 618 h_B_7_240 (@span_join (Z_B 7) 12 252 606 h_B_7_252 (@span_join (Z_B 7) 12 264 594 h_B_7_264 (@span_join (Z_B 7) 12 276 582 h_B_7_276 (@span_join (Z_B 7) 12 288 570 h_B_7_288 (@span_join (Z_B 7) 12 300 558 h_B_7_300 (@span_join (Z_B 7) 12 312 546 h_B_7_312 (@span_join (Z_B 7) 12 324 534 h_B_7_324 (@span_join (Z_B 7) 12 336 522 h_B_7_336 (@span_join (Z_B 7) 12 348 510 h_B_7_348 (@span_join (Z_B 7) 12 360 498 h_B_7_360 (@span_join (Z_B 7) 12 372 486 h_B_7_372 (@span_join (Z_B 7) 12 384 474 h_B_7_384 (@span_join (Z_B 7) 12 396 462 h_B_7_396 (@span_join (Z_B 7) 12 408 450 h_B_7_408 (@span_join (Z_B 7) 12 420 438 h_B_7_420 (@span_join (Z_B 7) 12 432 426 h_B_7_432 (@span_join (Z_B 7) 12 444 414 h_B_7_444 (@span_join (Z_B 7) 12 456 402 h_B_7_456 (@span_join (Z_B 7) 12 468 390 h_B_7_468 (@span_join (Z_B 7) 12 480 378 h_B_7_480 (@span_join (Z_B 7) 12 492 366 h_B_7_492 (@span_join (Z_B 7) 12 504 354 h_B_7_504 (@span_join (Z_B 7) 12 516 342 h_B_7_516 (@span_join (Z_B 7) 12 528 330 h_B_7_528 (@span_join (Z_B 7) 12 540 318 h_B_7_540 (@span_join (Z_B 7) 12 552 306 h_B_7_552 (@span_join (Z_B 7) 12 564 294 h_B_7_564 (@span_join (Z_B 7) 12 576 282 h_B_7_576 (@span_join (Z_B 7) 12 588 270 h_B_7_588 (@span_join (Z_B 7) 12 600 258 h_B_7_600 (@span_join (Z_B 7) 12 612 246 h_B_7_612 (@span_join (Z_B 7) 12 624 234 h_B_7_624 (@span_join (Z_B 7) 12 636 222 h_B_7_636 (@span_join (Z_B 7) 12 648 210 h_B_7_648 (@span_join (Z_B 7) 12 660 198 h_B_7_660 (@span_join (Z_B 7) 12 672 186 h_B_7_672 (@span_join (Z_B 7) 12 684 174 h_B_7_684 (@span_join (Z_B 7) 12 696 162 h_B_7_696 (@span_join (Z_B 7) 12 708 150 h_B_7_708 (@span_join (Z_B 7) 12 720 138 h_B_7_720 (@span_join (Z_B 7) 12 732 126 h_B_7_732 (@span_join (Z_B 7) 12 744 114 h_B_7_744 (@span_join (Z_B 7) 12 756 102 h_B_7_756 (@span_join (Z_B 7) 12 768 90 h_B_7_768 (@span_join (Z_B 7) 12 780 78 h_B_7_780 (@span_join (Z_B 7) 12 792 66 h_B_7_792 (@span_join (Z_B 7) 12 804 54 h_B_7_804 (@span_join (Z_B 7) 12 816 42 h_B_7_816 (@span_join (Z_B 7) 12 828 30 h_B_7_828 (@span_join (Z_B 7) 12 840 18 h_B_7_840 (@span_join (Z_B 7) 12 852 6 h_B_7_852 h_B_7_864))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_8_0 : span (Z_B 8) 12 0 = true := by decide +kernel
theorem h_B_8_12 : span (Z_B 8) 12 12 = true := by decide +kernel
theorem h_B_8_24 : span (Z_B 8) 12 24 = true := by decide +kernel
theorem h_B_8_36 : span (Z_B 8) 12 36 = true := by decide +kernel
theorem h_B_8_48 : span (Z_B 8) 3 48 = true := by decide +kernel
theorem z_B_8 : span (Z_B 8) 51 0 = true := (@span_join (Z_B 8) 12 0 39 h_B_8_0 (@span_join (Z_B 8) 12 12 27 h_B_8_12 (@span_join (Z_B 8) 12 24 15 h_B_8_24 (@span_join (Z_B 8) 12 36 3 h_B_8_36 h_B_8_48))))
theorem h_B_9_0 : span (Z_B 9) 1 0 = true := by decide +kernel
theorem z_B_9 : span (Z_B 9) 1 0 = true := h_B_9_0
theorem base_B : ∀ s : ℕ, HasCircuitSize 6 f_B s → 10 ≤ s := by
  refine prove_base 6 94 9 f_B rows_B xs_B pool_B NN_B HT_B PT_B
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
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

lemma lo_0 (t : Nat) (h : HasCircuitSize 6 (tableFn 16909548206933721088) t) : 10 ≤ t := by
  let r : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  have eq : (fun x : Fin 6 → Bool => tableFn 16909548206933721088 (x ∘ r)) = (fun x : Fin 6 → Bool => (16909548206933721088 : ℕ).testBit (tableIndex x)) := by decide +kernel
  have mapped := yn r (tableFn 16909548206933721088) t h
  rw [eq] at mapped
  exact Leaf927.base_B t mapped

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [13, 14]⟩], 15⟩

lemma upper : HasCircuitSize 6 (tableFn 16909548206933721088) 10 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = (tableFn 16909548206933721088) :=
    equalSix (by decide)
  exact congrFun eq

end PEqualNP.Outside.V_meta_77965__k10

theorem PEqualNP.Outside.V_meta_77965__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206933721088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206933721088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77965__k10.upper, PEqualNP.Outside.V_meta_77965__k10.lo_0⟩
