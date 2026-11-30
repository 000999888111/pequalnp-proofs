import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77051__k10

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

def f_B : BFn 6 := fun x => (18369895808707132128 : ℕ).testBit (tableIndex x)
def rows_B : List ℕ := [56, 4, 52, 33, 42, 3, 56, 17, 20, 3, 3, 10, 56, 42, 4, 17, 52, 3, 33, 17, 34, 33, 52, 10, 10, 2, 56, 52, 24, 33, 36, 42, 42, 2, 20, 56, 24, 52, 36, 42, 17, 34, 8, 42, 52, 52, 3, 4, 24, 33, 3, 17, 3, 8, 10, 17, 20, 42, 42, 42, 48, 56, 56, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 4, 10, 16, 17, 20, 33, 34, 36, 42, 42, 48, 52, 52, 56, 40, 60, 5, 54, 41, 58, 7, 57, 19, 28, 35, 19, 11, 58, 14, 6, 21, 5, 11, 37, 49, 35, 49, 44, 12, 18, 6, 18, 53, 9, 35, 12, 9, 46, 18, 18, 25, 12, 60, 6, 6, 9, 18, 12, 35, 38, 49, 9, 12, 26, 5, 18, 18, 6, 9, 26, 25, 21, 12, 18, 38, 18, 12, 50, 5, 6, 9, 12, 18, 11, 21, 25, 35, 37, 41, 49, 19, 35, 5, 7, 9, 18, 5, 6, 9, 6, 5, 11, 43, 49, 12, 18, 49, 5]
def pool_B : List ℕ := [0xc07014661d470, 0xa8011107917874, 0xa8440047417879, 0x50030046b17866, 0x4440a8741e45e, 0xa801014791ac74, 0xf00302c751e470, 0xc0501c701d466, 0x41901c751786b, 0x781900c661786b, 0xc070146619070, 0x1401900c7019875, 0x2c01070751d06b, 0x1c01070741e45e, 0x201901c751786b, 0x500100c661786b, 0x1700100c7917874, 0x40501c751786b, 0x40500c661786b, 0x782a00c7917874, 0x40502c791ac5e, 0x700101c7917874, 0x1c2a0207417879, 0x200501c751786b, 0x780500c661786b, 0x200b070751d06b]
def xs_B : List ℕ := [0x33d5ffe50344d211707f1dd400a27f0009e4100202e86a8, 0x9aab132b8ba358e4e24fd680d0b8000e544a8383922e30, 0x246cc24b562529e2958bc24e62440000100b06448414106, 0x59104ac45c38a73a18472b38c080006e610c9995803851, 0x1a0218d0ab9a445c1a512baaf0700007189313c1c4991c5, 0x13002f009000704250f824bbff800007e023ae9ec75305d]
def NN_B : ℕ → ℕ
  | 4 => 1
  | 5 => 72
  | 6 => 1101
  | 7 => 994
  | 8 => 53
  | 9 => 1
  | _ => 0
def HT_B : ℕ → ℕ
  | 4 => 0x51f0e19
  | 5 => 0xff7a1467ff0065bcfc79425bfb2dedcdf8964f77f4731c2af463aa52ee19886dec7dce96eb8d1ba4ea1d7d8eea0dfa2ee736890bde92b52adcc5f019da225613d7542c6bd23c0d52d232b2aed19f8277d1528c19cbbb48fac90c4bd6c585bbb4c120ce15bd676a27bc49dfefba8e14aeb83b9ea2af433349aa8ca14daa0a5137a99dbb0ea4d69c689596a123944fdde892e142f09043fcff87d742358545a7c777d1e6bb75cc2492752c9dae6ef4764264ca21b76330285a6247fcd16196cc8d5d8e0628590248df5274047a5263f13550ca2cd044c326774239638638c00e872e854d392570d17b20ff25441d1ce6411ad27cad16aa8f1a1599a4c713d68db50fe56cd90c357dcb0a4a0fd509ed036c06c4792a04922c8302294184011b4c9e
  | 6 => 0xffac5157ff62fbaeff568381ff452d7cfe81e61efe4e67defe27e923fe0acbd5fdf3d5d1fde12ba6fdbf26f2fd797430fd76c679fc914422fc818bd1fc637b0bfba7cc8ffb9b523ffb8ccebafb5b0a49fb19dde5faf0cb0bfa72cc55f9aa4f5af932f585f90dfe7ff8b56021f8a68123f872e114f81b0627f7e71a1af7d7417cf7d145aaf7b5887bf76eac6df765789df762c372f62f3ec4f5c4ff86f57cca8bf569f05ef4ba8a11f481f257f474ac3bf47168f2f44bc523f4437ecdf43d76b0f410f707f3e232faf3c13671f3c11efaf340c8dff2cf2e02f2bb4e95f29ae4f2f28c69f0f289bcf6f2449b33f20b554cf1e30d71f1cdc6faf180ab36f1478125f1372adaf0ab0666f07c02c3f06f809ef06d6a9af01e362bf005d534f0040415ef57d594ef434da5ef11ab2bef0871adeee52b82eec482b0eeb44713ee955375eda880e1ed41f461ed1fde7aecf33b9aecdf89c7eca916fbec80601cebd91595eb419f15eb329061eb1690faeada09afeab4010bea674377ea29b985ea178220e998b72be95cea71e8ac4aeae81628dce809097fe77d4b76e74b5000e6fbcd2de6c7d4a9e6aeb4bce59808c2e55b584fe55a6e5de512e7a0e505375ee4fdee00e4ee0d02e4da1269e4c6b2fce466e927e4633c9fe4386019e4204ab6e3d4d1c3e3c988d7e3c60cd6e3a3da8ae396d11de385ef3be3807f65e2d06332e25b766ce21f5aa9e2002232e1f72f95e1f4e662e171f0ade12fea1be1210f80e0fd9430e0933089e081456fe07ce4c9e07a3869e06c3d3ddf8f12d7df3b1da2df26ac6fdf0485c7ded3add2decefe66debb025cdeb53b60de2d1c5ede216541de11a5cddd823b91dd69d20add611830dd415b8adca38da6dca38d7edb51a5acdb36623ddb1944eedacca207dac72e4bda9f9c1fda7c95c0da6d1459da4063ceda2bc021d9fcc983d9c397dad9b76dbad9a332e1d9367cf5d8f67d9bd8e5da48d8d0b5c4d8c81298d8740cd2d851316cd81fb6d9d7de7761d7c092c0d7567df1d750d506d72c79ced6cb9df0d6ac89aad67d7eb4d67b2549d65f782dd62e7001d5e05529d5de2342d5d11e11d573d09ad54148d4d498dbb9d49768e5d4812556d3cc3c12d3a3a440d389d324d36f1792d34f58ecd33d203ed3095896d30805c5d2fea990d269666fd2308992d200b6e7d1dbdc49d1db9bbfd19fd26bd15fecc6d1474150d0c360c9d0925796cffa8f4ecfe200facf8089d6cf6b0fa8cf2d00cecf164a98ce41987fce3ecd47ce376bbcce238d67ce1e739ccdd75168cd337e0cccdef22accbbc337cc0c99a7cbfe2123cb979544cb77ff1ecb5cf4b8cb2e88d9cb1f92d6caff7514caf87b54ca6e11b2ca25d6f6c9b8b8c2c9a9d4edc8ebb721c862f63dc85103b4c842e223c7fd182bc7011c30c6ec438fc67b9a24c62fe334c5d3a98fc5cae257c5bf7241c560a319c492ea27c3c5ef5cc381a144c34f8c8bc345d538c325382fc2c744d9c29b13f9c29524f6c256f228c222ce19c12e0e57c10bf2bdc0c55d9cc0aa3021c0895c12c034d794bfec78d7bf78fe9bbf73038bbf64819fbf0427f9beeb7c83bead4ebebe9a23d7be675e6ebe2d54c1be043e12bd676a27bcbf22afbc7b2d5abb7e8bc8bb253b03bb0c42e3bae2642bbadd42a8bac638e1ba75ad42b9c73049b9b325b3b9818339b95bdfa8b953041fb9345abeb9012febb8ebf712b8ceff95b85cd439b837f99bb7b1cc6fb75cf3f5b7510151b710e6f0b6e9f106b66bc176b61ae789b6121fa0b5b17723b5757a75b54a0ecbb549e1bdb4e8b865b4999193b3d41e67b33108b4b30c2e16b290124fb237255ab15b9266b13e9424b0e19f93b0bde2eab07669d1b035413bb0087846af878681af7bf22baf74d091af02fb5eaed6c135ae719408ae32027eae1bdd9ead6f4e12ad03f18cacf45860aceae443ac65d1deac2fc6e1ac20e7e3abf1f740abd94bcaabafb468aba87945ab89612aab4cea14aabac440aa4787a2aa1390f1a93ed674a90e6271a8f7314ba8be2786a8a7267da89e2c3ea8829a28a82f6850a7e1557ea7600b30a7390399a71ef82ca6489629a5d51beda56d2338a56a04fba55a1849a50f742da4b56ffda498dd6ca44ac33ca3f32851a3ee4a2ba3ec7b8ca3cb65c6a3b4af17a37ff9daa37dc19ba36dde87a3603c96a31006daa28cf398a268ee1fa251be2aa1b62aa9a1815855a16d516da1686035a11ccaa4a0c1edaea04655d89fefd90c9fd16d2f9f9030809f8e3ab29f24f4a19ecd5da29e96ea699e900c639e2f83569dfe3bba9df5d6e69ddf6bbf9dc7fc5d9d680d6f9ccf5f2b9c64ba479c558cd09c3c94b09be9b67d9b729aef9b5628589b54a1669b5462259b3338d79b2a6b329b28bbaa9b20e8059af9f7fe9a5bae419a540bbd99ab372099810d199978231d98d4d51d98aea5559896488c98709bc597f3375b97a3679d979ab1769782b884976b48199741aef197251c6096bf45dd96b04bf79681b7e7966fd7b5964b61b0961978e895efd99895b1e0cf959a1bea957593cf956f4d229519328c95035e8e9477faf0944031159401bbc4934c5e5792f3459b926ee5f1924e14929249b4409235691c921ee11c91c387d9915aae40911219ba90b594139043819d8f8d596c8f8394698f7b1c008f7ac2df8f4c2f6b8ef253da8e35c76a8d8067238d7b157e8d3f4bf48d346bb38d22490d8d099d978ce8a37e8c4b1c848c2d05458c225e8b8b965fe58b55a5098b50140b8aa6e08e89d9deed89b1760a899843738972cd208965b56888ee28b088cea66588a8325387d64d4b87c653cf87a585c4874f7253871f50ff871e0b008713f23086ff0a5e86ee13ee86bc597286883c8486791050862bc73285f60fc585e662018597728e858111f3857b150985411c2e8528e6c584e5ea2484c9579384ae1368849f44e18482779283ea4f4e83d11d03838edfb6833930f782ccac4782a7d1a9820701d381f23f7b81d7dc9881c2486981924b378156155080d25fdd80cefe5e8055e2148055466e800754727fd4e8297fa7952c7ef265de7ec2b1d97ebe83c97e4fc97e7dffe9017d4d648a7d243bad7c8c3dd17c85ace37c70e2737bcb6a747bbfd25c7a98171b7a66aa4f79f600e479e047ce79c69a5979ba53e678f94f8678bc5fc5782df0847823b18277614f7d76e0c88d76caa645769f9eef760bff6d75f75e0075ea282275d6e03175bc75ac7580e57f756a8f02753bb71574f91e1174b2f7aa74b22fa274652d36743fc45c742c77b77366df97735d425c7329ea0a72e8b542728a3b94728541d5721b56737213496871d3b96b71b726da7198d70e711dcc4f711560377112ee167103b30a70b86e3770ab14ac706ce1c1703995f17029e31a6fe283206fdccea56fcd528c6fc6fa356fab3d066ec86a296dab8fa56d79235c6d66b0216d62ffc06cc196386cacd1df6c427f536bf200ca6bf130636bd838436b789cad6b4b9ebd6a41c58969c6d86869b98d6669a9174669954e4968dad47968cc5a3668c475f368631f25680ccba567a9c3d767673c46675164ee66b8b6ab6645d42665ea92fa65e9815065cffb1c65957033651180c964cb864f649ecb86646982c4645c0653643d62f0640e9e4263a981dc6360610a633753a062fa325f62585e49623b70c1621f6e1061a0dbd661742bea6153e51961258b9b611a46fe60e78e4f609e1093607e584c60372678601afde4600562505fb401b25f303ace5f1ffecb5ee7d2fe5eba36ab5eb94edd5e8c1b0c5d3ce5df5cd1a6e75cce047d5cbdeca05ca5412a5c46de045c1892fe5b528cc75b50b4e75b410a645a995eec5a66f2a35a664ae95a65ea4959c2fce959a28e445970172c592f299b592b16cc58e46bbb58e15f2758d3b57a5876d1ee585bdd91582fd6bd5813442c5784c76256ed490d56ecc77956eb306e56c4b2f156baf4925696e68d5686006c563ec90056075a5855e93fd7556d93675516b89c54e5c6ce54973164540e320053c2cd7353b593a253a685f2538dbc8353343bc253040b38530362b252e778a752e74d9b52d1792b52c3656c52b5bbfc5262c8e4525eb22c525de765521bdb8452183e0f51f5663351d94efa51a88936518de30e51458dd150db8ed3506cbf63504998004ff0ea014fdce47e4f8b74a54ed10ff04e859c004dd87d204dd7972d4d36fd5f4cf331974bbb688f4b6d9e1b4b450d774b4211d84abf4f534a9f17254a4fe1c249623dec495e0cf64916dd6748f4f01a48beb2fd48b47b9b48681d5847e0a38e47a94a7c47766450477205c24739c90d46d865ba4641d296463481d246289b2f461b0d2145ee5bc4459397c4455cf58d4529ed064518889144ebd3ad44e93d1844e7d140446cb35f443b21c043aa134f4388b0164377b846430d766742f5299f42a33729424a98cb422374f641e69202417c52c4414ac12540f57c3e40c30ff540abfbce407b8bca4067a09f405ce9dc4046b83f402fd5493fd503983f9986383ee9c9043e90ee913e44a5a23e3dc8cd3e384b493dc95e1a3d7eb98b3cf303df3ca3cf703c8b6e793c40983e3befe2ce3bc9b0b93bc8e6ea3bbba3e73ba31c5b3b9744703b863ee73b7cb8533b4a1bf53ac8fe693a976cca3a93371d3a8f46583a6ce2823a5114733a1cfc5b3a02a34439cf31e739c78da639b38161392eb0403911d94e3902b6e239001d5b38c00e8738766268385c0b36381fd6b837fcde5237c7385a37be2ab2378e12d437600ef7375fa2f437588adb37107d5e3701ad3e36f8f25336e97d6d36c760b4363e4fa535e2bf61356d47da34e0097634d6d7bf34a537f3343d51433405265733ff41f933e60dc933bef22f334f4ee93308dc6832d2f73332b15cd03294f35a31e8700231dc2eb5311d2d8530ec826c30ba6b72307ff71c30417c55302dae263026893f2f8afb4a2f22ff082f17ad6d2ee3be252ecbde612e5525de2e4f8c6d2e2383642dd8eaef2dd65ae92da7fed72d9af9ab2d85914b2d556fe62d1b27e52d0b9dd42cfa51b92c73b6462c53cc9a2c14ac1c2bd7984b2bbaef342ba152052b5497ab2af233132aee305a2a973f122a5379a82a1ee80729ebe1e829c8fc4529c29f8b298cfc98295146f12947578e293b91be29267e9029244b81286a879a2864371028111db527d73ef127a6de772742036f2725356426f2ad9e26f2910126d7a91c26914fd226886b0c264d730925ffa895256b738d250936fa249d2d862432d4f724257b6c240c136324024d032378c16023513735229faecb22831c3a227b12f22270f7262204103c21c6e21921b0e2b521686d2c2122f7cf20f38a1c20ece5d620d3dd101fdf71ce1fd4f2311f3aa3b61ed6817e1ecf53151ec622dd1ec168b81ea0eb101e4b05d61e19d05c1dbc2c491da8ac611d4ef8a81d48fa0e1d4313851d237e061cecf2d61ce491961cbbe8a01c7f38681c43bf5b1c3edcb31bf961111bf47a341bc7be971b7a961c1b1a5efc1ab9ed8b1ab3a64919f807cd19b17458197eec9219770ce01964f9ba1926f9141917572c189060c418232d2317f7b28117f24a9117901d1b17850e59173914121713112e16fd6f0b16dfccf116c8aeaf1685c53f1662ad3f163526d516313d3b160d0cc015dd762915a30c211575bc1914feecfc14d6a5f41494adbe1453210d140a14f513ff003113eb8ba713bd445513b18d3813382d1c132453a912f1402712e18fd012b1e13212613125125942d41233b59d11e63c5e111cfc9310a96ce5104b88a11041cb2b0fe2398f0fd539020fcb1cd10f9066010f8a84d70f68e2390f616f610f0eb7f70ec6a4ec0e85c1b30e7ce7e10de62a940de159630d815c8c0d6501ad0d5b28060d07ea180ce6a5e80ca9905b0c5bc5e70bb806c30baf37ff0b8511d20b65544c0b32e8030ac9ed010a9f514c0a114d4d09a9b7e7099ad96708f1c04308e7305808cb7cf508b58dde087bb2c40868656308602d8e07ac6ea907914ede077dc4d60770d08b0762dbed0755af8b072ffa6206e5d71406a7d3ab067cf6ad066f3886064cf9ae060228f805d84e25059136a304e581c804e26d7e04bd92e0047dec6204779cd504727b520440d10f0422b9d003f764cc03cd9c3803a9c96d03346209032f2e3a02e83cc901cf937801cd324501c7333a0138f33b00125ee9
  | 7 => 0xffca7e9cffc73d4cff8b09d7ff82dc1aff4ed208fdef4544fdec6345fde12ba6fda4be0afd2ed550fcecec9bfce4ba6ffcdcd3c6fcd798dbfc9aa93cfc914422fc6fdafefc6df840fc600b3ffbe49e37fbad0c41fb5b0a49fb57fa7cfb4acdf2fb14a2d4faf0cb0bfae348ccf962d7caf9172a41f90dfe7ff8d230a0f8cf87bff8b56021f88fff29f8149221f7e71a1af7b5887bf7abcd56f76b8901f7440f79f71c5372f7133cb6f6c33a3ef6238856f5f8a3f8f5e754e1f5c4ff86f5838ff4f5550fddf50688aff4ff7ba9f43d76b0f3d0b11ff3c11efaf37378f3f3059159f3040c2af2c6afbcf26ca154f2537c40f21748cbf20b554cf2075e32f1c69ecaf19c4be2f18713b2f0e6ecc1f06d6a9af005d534ef434da5ef2cffbeef2728d4ef11ab2beec482b0eeaa2780ee8ead6dee690571edd944f2ed41f461eca916fbeca1e06aebeec924ebd7e9c7ebc56de9eb84d47deb50e130eb419f15eb2dec14eada09afeab1b780ea91ab75ea29b985ea1ca497e9d5b4f0e9835143e96d4e49e924b57ce8b44e3fe80ed6d5e75675ace6afddece699a264e6343a5ce60b229fe5b8cd54e5afb10be59fbf20e585ebfbe55c56ede4d88723e4b777e9e48971eee466e927e400c74de3fc1309e3baba04e39e6a9ce33c0fc1e2e6733fe2a3b6dce26bd554e2604acae2472ecee210ae20e1991153e152198ae1226a3ce0b271ace08395badff7b773dfbb83fedf8f12d7df8d8f57df787736df217ec9ded3d858decefe66dec756b0deb78b37de554ce8de11a5cdddd4bc08dbd23bb8dbb0d6fadb5937f2dae5bcf8da9f9c1fda70f9a3da6d1459d9f5b344d96452cbd93e05c4d8fc0408d8e5da48d88e0eead843fea9d7f86934d7908863d75f651cd715b0e2d6e82aedd6cb9df0d54148d4d4c17585d4a027c8d40f4757d34f58ecd33aa63cd32209a3d2f3db59d2e1558ed2a69c9bd2340719d2259b2bd1d114ead1a54730d0fddcfad0fd1868d0c360c9d078c1e9d03cf0fbcfdab2accfba5a24cfb7e4d9cf918623cf7240e6cf520109cf1fff89cee1d673ced30b5cce6f6f16ce5e4617ce4b71fdce386b0ace0d7c5fce0b6958cdecd36dcde85351cd8ae8d7cd4c9060cd34c610ccea5211cce586baccb7f015cca95345cc9f449fcc91632ccbc3b2decb4cf664cb1dc08fcaff7514cac1adb8cabb283bca74e26aca4ef21eca1cc757ca1374aec9429091c8c38d2ac8bc87ccc866d5e3c85103b4c8304b21c808fa8bc7d1c174c75a2804c74db479c74770e9c7231413c6f1511ec6eb3723c6dfb30cc6993c05c67d756cc636fdb6c5f189d6c5d3a98fc560a319c510bc11c4e9cfbac4b9ec15c430d95ac422ca31c416c50cc3c5ef5cc38a1beec2c92fefc266f1a0c187e683c08527e8c06fbfb8c04a169dbfbdd0cebf68090bbf409491bf3b8fd6bf050dd5bee90e10beda8b11bebb55f0bead4ebebdd31072bd7b7899bd4878d9bccd7033bc9fb3a2bc9953bfbc23408bbbe017afbadd42a8b9ec3ba7b9bd428bb97e26f5b95c4161b924d926b9171844b902b9edb85cd439b839f257b837f99bb80ae600b8016482b7fa08b2b7c1028ab79630b2b6fbdb0cb63545f7b61a1bd8b5eda375b5c952c8b549f4aab5301a21b5218f8eb4f1efacb4cb9918b46ca2e4b4525b70b3d6ee68b341a40cb3102e43b3057097b2d598fdb2c263cfb2b4c696b24a0fc2b21991cbb1a7bb5cb15b9266b12e5721b0d3c825b0c1d7f0b06d6b22b04886b1b040bbb4b03f4506b00b2cd3afeecc5fafcd9f25af00de5daefdad6faec6cb76ae77e68cae717260ae15d887add9a512ad7f6160ad505b19ac807671ac787a9bac2fc6e1ac107dc2abc84336ab92a0e4ab137981aae3e3ceaa43eed5a8f7314ba8e09e8ea749b0aea7499b9da72027d4a6b57fe5a69d06bea6489629a5ada784a5ab1e41a59894dea568cf9da55d2967a4e63691a4aed1d1a4620f53a447c993a42f2dc4a3ff29cca3ef0bf3a3c51f4aa34b1992a3485f9ea2ef5908a2e7aa63a2ccfaa8a1dfbef3a1c5d4e6a1c4aacaa18d1d51a1815855a1686035a15768f8a06cc9599fee4af59fc10a7b9f749c6c9f04c7249ed44a2f9ec5e1d69e1c26689df98a609dd768819d754c199d5b3a699d4a71399d203a599d11caef9cf8fc1a9c98df459c5140229c1466899b5f216f9b0487a89aef35a39ae899f79adad6489aaeefaf9aa4149d9a571c699a2a44ac9a27bce79a1cb5ce99e218f499d8a59f99a87eaa998a9c809941bed998d6bdad9820f5d49803d8ae97b0a160979ab176976ee98b9731be1c972fe57796f8a74d96d4088796826e819632c9c5956f4d229561122e95033a6f9477faf0947190539450e9be942cd86c9402a60d93b2689f934b3aaa930fb4e892f94b5592f52a4f92d80d299299b240927d1faf9270e5e4924e14929235691c91ed0697919106189186a3ca917bf1569109b17e907fb109907135db905ada0f900e27558f68e6a38f4c6de38f3158848f251e398ebd88d38ea0b1688e2143618e0972378d136bd48d1150868cdc1a3c8cc8df988c89ed6c8c83ce0b8c4b1c848bd859aa8b69f9748b54d2998b0aef238aa6e08e8a93bef089d9deed89a785b489998cd189211e1e891324d289018af2883bdc4587cdbae9871e0b00870a851586e5fa0c86ba0acf85f5b0c485df239e85d7799e858111f3847eb119847843ba8455a7b284462a56842e91b483d5bf6d83b757bb837291fb8355196c832e79b18322f0d7831010c08301571a82e6387682713c90820608c081f524f181e03fd3818e507e81299e4680d3b24680c082b9805d7b838010f67f7fbe51d37f4c78357f35414b7f162c607ef265de7eefdf387ecd85b87e8b8c367e69a0657e4c1ba87e294de77dec0f6b7d8ddb6e7d7548a57d5f05227d4036a17d323bdd7cc9596c7c37c3f97c1f27cb7c13e29f7be7f7717be13ca37bcb6a747ba7e6c17b5f57c17b2ceb787b10c5547adafc237a39796179b5f6d979a603be795da2247924c7f878620fe9783c8add770af00d769f9eef763dae4f763d147275d6e03175d2d066758d960e74cd4d66749122c0746c7ec774658f897414d60073d3c953737bb4d17338378e72f4b42f72ebca3371f48a267197cc5b71893682716613017113f12d701deaca6fef06296f7468176f6b5d9c6f5f61136ee2f4386eb7a1a16e6d28226e0c6c096db92a6c6d66a2676d53e96a6cfea58e6cba67936c2310926c1c484d6bc741066b40c2c66b046e9a6a7641cc69b728b369954e4968fc0ece68e2af0b6879c35468631f25683ad6e267ba494767a9a0de6785bb9866d3c04566abd77e66715e0a666d2169664b5133662d6fcd661688846513ecab64af2b40645c065363ccfa7e63cb01af63c2ed7163bb2274635dfd7d6331d141632627e963004eca62e0947d62a76c0b629956f1627b451d6273b0bc626ef4056239f8b86210b9fa61a3508e6143e09561064f82609b41436098800b607e584c60698418604ab597600d74be5ff2e15b5fcf5b115fa8f6565f2246435ee168615eba95645eb2eff35e9eb04c5e8f56ef5e1b444a5d7f8cf65d4f79985c72d38e5c1892fe5beecdee5bc8fe145bc084dd5b5d659f5b3311265ac91f4c5ac4025d5a995eec5a92afa35a2fe6a559d9b4ee59c2fce959af304659a836da59140b1258f5a1fb58e15f2758a2c77858911b6f582fd6bd5813442c5802b52357ff9b9857d7cc5c57c230535781289457700e7f576972b35717b58156c5805256a8b8365661ae2b56075a58557ac73155506773553f118a552595e555041b2054fb5b4e54e8e066545a46d8542f8f8252abb453529664ce527f2de4526006d8523db51f51f1c51551d01b5b519d7cd1519cfa8750dcd8e9501fa088501f8050501346054fe762e44fdc0cee4fa0aa0e4f81b0924f5dcf384efe89414ee81bc84edfbac04e3ede324e27c1ac4e272fc94e1b68bb4dc4f17a4d971c8e4d6140724d53625f4d07f4d04cb049734c9d91204c8a678e4bacb27d4b86f07e4b6d9e1b4ae77a80495d3220491312ad48f5744348b47b9b486e7674484b34e6482c666547fdb37c47dca6674776645046d710c346c5a16a466cd185464702ab460513a845fcf51845f0af3845b1eb0144afac2944ada4a0448a04f944657610445c5a4f4445d62343d826854363209442fb62b742f5299f42c9d118422ce90241d3cab54199d5e54138451c4112af0640f57c3e40c30ff54004542c3fb97d2a3f51bf4d3ebb8a743e96abcc3e014f633da80f9c3d1987cb3d0d4f973cf303df3c9b84de3c268de53be971143bd5eb0f3b81b3373ad888a73a84ebd53a473d443a2db5093a02a34439c78a3139abfbe43911d94e38e9742c388f02dd384b072e37f917d937d67a75373750c536fb1faa367bbdda3608ea8835e775a835d3c9df35c4e5d13580e19a355aa6933446f02a33d9f1ff334f4ee93344322a3334d1f232cd4c5432bdee1b329ebde2329b521632698d953200958231839a8f314ff25530f86e7830c5e77930407cda302edb0e301d94a02ff7190d2fd124352fb7a05f2f3f30cb2edf39c32eccc8132ec199fc2ea752382e7cfdbf2e2afa822de358002d939bcf2d1073012ceb1d2b2c7530d42bd259422b78f56a2afb25222af0bb242ad746222ab33a4c2a973f122a880f3f2a6fb0bc2a45d41e2a3859fb29c53c9929c38fb929ad292d298dac47297b86b3295146f1292e5e382925ee6a2881c4a9287215b028329c9627cab64027abcfe927a6de77279f782026f361fa26d7a91c25ffa89525d624f72543e537253d1ba724e7696a249fbeb32442c41224257b6c241c85e22375a51d23696ce92355f924227fab0e226eb0e12232086120f38a1c20e1092720d6531920bd82dd204a00f920478c93203c250f20298c5f1faee9981f310cdb1eee64c91ed0c4af1e9118091e3da1641dbc2c491d237e061d063cdc1cfe5b2e1cef05f21cdcf5ba1cbef37c1c3edcb31bf4de571bb53da21b80d76f1b3574821b1e35741ab3f0c31a831e131a4be4fc1a0dfa931990ef441964f9ba1914a28418f0dcef18e8e4aa187b815517abf25f17850e591767caec16f12ba6167b7b8e1613bdb115ce0cea15c829d615c48c46151db74e150977a714fbdd2f1494adbe146523bf1402ed6e13e83ef313b18d38138d23e41370d068135aa638132728771301980312d7c93b12911f451233b59d120bdc4811c583cb11357978112884d41106cf1610edd6f610e7f22c10d0e20810b6729f101211ff0ff98d390ff1ebc90f8a9a220ec6a4ec0e05a4180de159630dc612040ca9905b0c5bc5e70c2474e00b2d3c510a742c3a0a114d4d09e2bb2209d5028a0959dcb508d0c88008cace3308602d8e085468ca080f4b5e072ffa620712bda9066df8cf062e8c690627bec00603c03a05bc6e1f058853320569509c054a821b0486fdc70469cad204559a33039f02ae03904b82036781390342b193031b10ce0300a3ae0297f29702733cba0268efe702357a5b01969d2c0190ce710151325d00eb95e800c2759a0051d5af003190d0001eb696
  | 8 => 0xfde12ba6fcd798dbfc6fdafefaf0cb0bf43d76b0f06d6a9aebc56de9eab1b780de11a5cdd078c1e9caff7514c9429091c430d95ab902b9edb8016482b5eda375b3057097b15b9266ac2fc6e19803d8ae8b0aef23883bdc45847843ba83b757bb8355196c7d8ddb6e7bcb6a747338378e6d66a26763bb2274627b451d5a2fe6a557c23053553f118a527f2de45013460546c5a16a4004542c37f917d9367bbdda355aa6932ea75238295146f123696ce92232086120e109271990ef441613bdb1151db74e0c5bc5e708cace33054a821b031b10ce
  | 9 => 0xb15b9266
  | _ => 0
def PT_B : ℕ → ℕ
  | 4 => 0x3a314
  | 5 => 0x18930300bc341004520403d03400294321031434001a8331020d305013b3050000351032d10401243140052325033b20300b83420032321013b303026f321019b33100b531300053210130304019b31402d121500393420024210023d3310282315032d1020279213005324001c131300f53310237331037b321016931201f0323008233102a6224004b313000d31201e6221000333000c33210105101012031500bc351032d10000f9325014031201cd20400c8325002834100ce340008f332004c31501b432102f8203031e330013b34002b120300a532000c03520294351031430501c1303008f352008620302bd350004331200eb32101dd230
  | 6 => 0x266361004736103dd20602ba3400083a1003353600056306012d2060171a05000520100c5b3500c931601bd35000cf210003936101c136000a42030046b41003436100ca30102ca10500073100398b400279206024172300fc3010298103037d30500713310046a2100d7330010d7200029204030f10402b136001c621603d210003bc36000b722100a0714010020601aa36003b720501c371301103010006206002e7010013201019a21503bc35002ca72100733160187705032336003bc3300249754008e72402f51040393100003a2100190315022c2200030b21008bb02001836101ae33002c6351008ab45000e2010154b40009e210008b100006035000993010298105005bb0402f5a14002ba200140205005f3160046100008f30100a93620265305031120601632120208a20007b714029810200fb3600273a350083610014cb40007d316015330100dd361001ea3101c2360039d7040203360006c71301c3100021775401a336103927100066b45035b206016834000e3a05026f361039810001de35102aa314004136003a7360000732002731050178206024910402da31502202300160704028d340019336001bf2060389704018621602307040132212015b306006f3210055b3403973060249a2503cc100023e1040273101014834001933400272101034c20601d171300c2216003e715004ab3501c0613001533000eda01032420601692060046b45001f2010046b51028334101692040112a02003eb15003f3400383206034f7040169205014b10003c410001503010249105005f20201723610211315025f206022fa20035910000003410030b1402e6306029810402171040272a21000c340002eb350043201032f100036d304019330502242040176361002bb450249101031d30100093160014361037834002d9312019971001b4305034f1030111205001b32101d63600027b24019332100ed714023e103000736001ca3010149301006d10003c635000a0a0502e5301006f340021b361026530303bea0501c37540195613011210100223060212100005b721008bb05010635102b23600217105010435000393600127205026f31501e130500d6b42023071200fc35100da351021010100f7341010d7500011316012f361021710100013400321306001220102e7210020c2060089212013636101c0a01021010400eb35001a831202d9302022fb0101092060107a01037d30600c5703029810102fe360003e714019e32300e034000603300056304002336002ba36001c31040066a200291102015d35202fe34002d7350023e10503653020005206010db15022f70401c3a250055a05008a71001f33010343206013f61300d610101893120203340027375000f920600fa361032f2030242326025a2060171751021b315008ab3202e234001753120263350005f226001a352002836001c3105001835202d73600340a4202171020104330019734000bf2020003302013e36000f23610168350023a203005d22001903160199104027920501c3103006036000ad30601c3a1500e3b35011c360007b70401a636101e130302731000098350000220102472050187105005ba0103c33500286206004e2040199704003e70401c930602011000009226005bb31005bb05023e1020236203017110100a520303b421000c136100003010255305021e203008a10101b534000bd361005bb2102cca30003c35003843060295216032b352034f70300f23010046b31019510100eda21018236101ac3400125360006b20202c23010055751014fa010081360027b2030005205002f22302f4100014c101014b10100af361025a221039ca3002ed10001d7302023620401402040210103014e2160171105037330100a0b4503c63060002206002cb3100393010171100002bb31028a104002e703014f703002162100333300171103008b7210052340030d31600b9206029630602b23610212a30014833002171000030b05038136003a410000da36101a6315001eb4203c334001aa350036d30601bf2210190314032fb2500c5a2001d920402cf20501ed360021f3600217a050027751013e32101b43150154103005e20500713610371704011210202f9301006f320010a301010d730014c103014b10200c63050199a2002101000192360013f10102792040121313000c3600065320010c23000df312006cb3501662200190301035030103d2b30011f361003c36001c6215003e602010da25002b100020e302028f20601d9312010321602c6301019a3250030100003c34002903500055b3501e13060052330013e350023133000ee10403c630401711040083612001e10100d8206007e33002a22060230100010d10500eb33000f6206004d360008522003dd203020930602a43500087360020c204007ba2000c43600092360010d103004e206015810501a634100133020023350002cb40035b2050030b1500d9104015410501cd31201cc21003a135000d610200103200032361027b2050292210014c105014b1050210102002cb4500cd204031c2050272a3201ac31200f510100e6360011e3040027b250208101008b754034c20500667040191360026334003d73060021b42020110200ee10200c5104014f6010015360023a2050306205004e20300c3206004b360037520201e2205003f350011f3150004310019c21503a235001422060255306004ab01000036102e23600044206006d7510056305006c75401c234001ed30400bf203005f3010357223000b34001223020096104015022000d4206010d104028d35001203600172351034f610005b75102bb206008e1050154102008b104011631600da3410217a02008a10202017500113315014c102014b10302cb350031c20602e63040160b3001bd360028ab450083104008ba35019736000f5710034722301bd340010f36001f620400f510501e410000ee105007b10503a136001a6301030e20601b43060345350030620600e630501ea361010923003be100006d10101df361008b105006c1040065212032220602bf34000661010096103005b100002c7510093206006da35006ca250378350005b101008b10100ab33102eb3010027753014d3600392b150083101005c2060021100001f20603cb36000217250083103005ba25010d102007f2060386b42028d360010d100030a3010303350004a1040167302006d10500563300046101001b340006c105033b1000049216023e100011e3060060312003e10402cc10001913040173350006d1040230b25022fb45005b10500ea20201711020066103014ba30004a701002e10400a822102ccb40005021002fc3610193331002c10100c031602bb205002b10102a4306005b1030030a250040320007220200ba32601c23500160103032c30101d935200e6340002710300eeb30002ca250096105009235001581030212b210021105015410401483600345360001e102004a102008b102014c100014c1040077206014b1040148350018b2040046103008a105030220600a6315028e206036420603861000021a3203a4b4000301050208b15003e1030083105035e10200603400201b2403d9206002c105029520603dd205003010300612060083a050027105002c103002b103033bb15001d206018d36001bc203003072101e4b45030336003092160066105019d36000d22040171b21011036103401000107000000e20603c336000c1341001e104030120501d9302005b1040303340011035100ef2060153331004e2050371100021b30101ac3300110341005510402a430400c221401ab22100fc361009610201043600107104008d30200f736100f6216004a105005136000ed000003ea21008b103004610501df30601c0b25036d305013736100f7351003e105006a2160323304003e1000056315008310202e235000e3000028ab40026021601d634000eb36000373610219361000c35002d820600ed10402b23500030104014fa2100eb340002e1050140206004832600e036000fa30100c135100d9000016f342034436000423150304101002b10500bd301039f201003e3150198360026336000e0350038320400e3103002c100027b206006d103038910403512060378360004831400e0330039c100002710402f4102002e7040294206031e36000d910302cb360026e2060199b150187100001e105031835000c5000005b1020195b250250220025b3130358206033d3020031206020021602883150249b30001ea0502cab15026635102dd1010251206022221602ba3500187b4101e5361033b75400c510301cb3510112a31034636000c63060270206004610202e420602f7350001c32502fb206030a3610017335003e10202d41010021b40012f3310249100013e34000a00000377360003422503891030224206027b204000c3260001310029221602ea3500018331000b34600301020121342009836000cd206008e000022fb310107101026021502aa301008b00001283600160b35002c102002b10200a01040158b35009834000d122600830000187b40025022601c421600d1363014cb45014bb45008e10402dd7240021103033f104010a34101aa3400200201007b000013f702001e1030093205032d315001a342033fa25001834202ed75103a410200a8313003f36003a4705006d00001353400235216013d31602e6305006c00002bf360031a32601d721602a03400010360002a32001a136102e0206007b10400d6a310201b2100b2361007f20502c636100d910002222150273b450015340026436001c7216006d102033f105006c103038f3600348a150055000032fa030066104018235102a636102d220602d73400322204024720602f931602643400112b45021131403cca3000523600091204004a000033f10300e833001e4b31033fa15023d206002f20302ca7530009225023d2040347203005235002eb3150055103003e0000107b450188216023d20502ed10103d27040197350010831602942020249b35012534000372260021b0200fe3600030000004610403a236002bf350002e000039020600f5b2502eda35003e10102643050008330001e100001b350038520600bd34100eeb3500edb450098330001ea010027000019a2160030101010d740015236102ca100002e103032f60301af2120021000016836001612100000351007935000e3b34008e100001e000028336102ed10503b2203020c2050241101023a2060159206008b625002710202cc10502ca10302f5a15002334000d9b350217b35008c20600d6705026135102a03500021104022a306001b36000b536002caa25011f34101fd36002cb340
  | 7 => 0xcb460018a010018b210025a3600011000000104002fe0100231030002b30001e71300066040026b300025a600009a300024a26001b2060000b20000a505000bb010027106000ae2100333600005a500017614001e706000c210000ba410031e50000bb4600333500000603002510600221030016b010016b310033330002a104001161300207500022401001fb300026104000af02000ba01002910600241060022a15000af2300001000033b40001671400231050004b40000ab15001e705000b6060003e310019b60002b6050016a010024103002b206001f100002fe03002ae200028605002810600231010011206000f3600025a300010a2100221050003a200030e03000e72400047600009b350020360001a1000008b010019721002ae03000b1000002b320007b450022102000ae530022a050007b500015606001c350002af41001260400187050004b5000066050019740000b605000b7060034e030022405001eb010003e4100271050001a30001b6040022f43000a504001cb6000261060018a31000e2060006b410021b5000027040002a300003e2300291030025105000d706001ba21001870600047210021a360012703001db040034e050005b35001ea010024105001a7130004b2100035050011704001ca50000133000107040003e240010624002310400281030010b41000a400001eb2000211060031100000a50300112050022f030030e10000db30000ae0500221040003f230010a500005a300018a410019b3000166140003e500003b450022a04001f1040020a36000bb20001d3050002b250005710000f7210001760002710300056040015b51001fa260026103001e105003374000023060009b50001d104001c1050001b45000a40500251030008603000ea04002ff05001d7060025b50000e100002ff0100156040003e53001ea26000d614002010600117030000b41001da26000a401000c61300056100017603000571400101000006a060026b500022f42001f1060023100001af030019b400012b4100067060020104001b1040007a60001ba060022f020003501001a104000ca40000a501000af05001e1060016a21001ae13001ba2600207600018704001a402001d1060017621000b61300246030022101001aa250004b600000b2100211050009b600020b500022e530020340001e103001d1030016a61000b704002d606001b106001b60300191050031f02000e6210001a600022f52001170500166020010b52001a105002ae5000035030001b400019a360016b21000c603001c7500001721001a10300181010022f040005b100001b60001c100000e7230009b300019360000e604001d303002ce050013606000ae54002010500086060018a26001a40500191060007b300003e030020a400010b620008715001f10500187030020a60001171000117130001a400001b500007b200011616000340500166040016a510000b4000211030000310001e101002af400022f23001d105001810600171050003404001c106000af210000a600016104001770400286060004a40000db5100116100022f130010b32000cb410006715001810300220000016a26000b6040020b3000035040002606001b105002c703001760400021000034f01001d6030015106000bb410034a050005760001db050011a2000041000016106000db210020103000d10000141050005a6000171000034e04000cb610034e0100191000030e02000e7030017104000561200034000013104001610100193050003b310014a260022e1000191020004b300033b5000121050013a260006606001e102002af010002b41002074000056130008604001ca40000bb61001c1030011104000f100000cb210009b360003e510002b310008714002fe05000672300141060001b3100186040008b260018105001ae0200067030011a260030f0400151040007b4600131060007a300031f04001b2050001b2100057120005b5000276060014103000ba200031f30001a102000bb21002af50001d306000670400131030018606001d100001ae54001010100081000003f240011106002110400246060021b600027a21000a6020003100001760500121030006b46000d716002b10000267600017106000c715001670600126030016702001610500111030011a06001af5300086050005b360004b26000270500191030029b30000f1010003f500019330002ce10000c721001e6060007a400004360001db030026360000b715000fa360034e02001b70400116030009a20000fb500030703001810200151020030f020008724001161400101040033340000e1040014100000570200241000003e200022e020013a20001af130009a600015100000af04001f103000d106000f106001ae15001ae050013105000c105000ea26002ae0100116050002b26001af34000ca610025b51001e1040012106000f1040001360000c610000e7060011a210003403001d704001c104000f7600009b20001af2400171030001b460003f450011105002ce040016102002cf030010a60000340100083010022e040005b60000b1050000b46000e1060019760001d7050028100000ba610011a05001b103000ba21000e103001131500006050006100000a104000c703000d104000ae130003f25000c103000a4020003f20001510300101060009a500002a21002fe020028a300012100000b101001410200035020003e4500091040001a410031f500004a50001310200081050029b600019104000b103000710000017400009a26000f10200057160029b500008a360025a50000ea060007a260011102000a1000027605000d604000db50000a1030018104001ae03002d6040005602001db06002af20000ea21002760400091060003f4000061050008106000e1050006206001ba050002761000710600137060019b05000d1020006a260015a30000fb40000af5400051040009100001ae34002ba30001fb50000c10600041050008104001760600276210001750002033000101030001761000b6030007103002fe040005a16001ea20001af020000a400004a36003150000117160000765001a500001610300061060030a10002ff030016606001c721000b106002ce0300106040018702002a750002ff0400147060024a060018206001cb50000f1030012606000510600031010006103001ae0400242060021360002ff0200041060003e430000b10001af0400034020018605002d1000018602000b7050020100000a105001ae1400021010002602000510200151050026b40001cb30001fb400004104001ae23001410400120000002a360012605000d6240001101002cf0200057130001b30000d103000910500110000028a4000087060000105001e605001e704000561600081010001a2600116040019730001ae21000c705001ae530007105002910000121040005b300000a26000cb400015a5000021060025b420003103001110100331040022e030032104000e204000af53000b1020001106001af230002104003110400337600007b600031e3200061010031f10000010600067050003f51002ba40000ae020033750002da5000011030021b30000b70300337300033b30000a102000510500001030004101001010500176150026100000536000301040007a500030e32003040100217600002621001b6050008614002af030009102002f103001860300177140016a310008103002f401000f105000710200246050020730002fa150003f03000e6030003105000d7210000703002e105000e0000018b450018b51001b606000d0000034f040030e050020b400033b600002105000c000002da360016603002f1050003e400005715000e1010001730001cb400015714000d60600011050010b60000d105000af1300211000026b60000c104002ce020017a210000101000510100251000004a600034f050004103000b000001e6040017b26000af34002d1060021b210016b35002b6060021b400003f53000af240030e04002e1030000b60002c10400217210011606001d7030030f05001fb60002d104000fb60002ce32000b104000a0000010a30002c4010011b20001b1000002b06002cf050020b60002ca150003500000af0300193400003102000cb600022e050002605001e70300087160010621000a101001cb21000570400090000022f10000660300021030008000002c1050001b10000ae03001660500117060019b210000721002cf040013b0500107240001102000e606000061300091030020350002c1020008102002b1050012b46001670400001020030704000a500000710400167050028a060022f050025a400011b15001af05002ba36000600000013400010b300016703000d704002c4050024604002a103001e7150030f10002ae2100050000018a060018a6100331000004000000c100002ae40000521600061040003f430000705003170400157040034f03002b106001bb310010a52000c615000fa400031b30000e6050031e300010b56002ba0600197050003f3100051030029b400028105001b714000ae3400041020016b51001d3040003f21002a105000c71300013500003000000b61500027060008615002a101000ae04000fb21001b6210031e04000200000282060029104002cf100003104000b71300271000031e0200197250018b0100197150027104002a405000100000261050030f03002af4300021020002604001e6030016b610000000000ae140027a360018b31000eb15002da30000ca41000fb300034f0200086160027a300008704000ae230001104
  | 8 => 0x1030000e2100004000000a050000105000010100004050000f4300001040000f4100001000000e530000f510000f210000e250000f130000f03000000000001020000e130000e230000e0100005040000e020000e510000f010000b240000e4100005030000f2500005010000f45000040400004020000f0500005020000f530000e430000f020000e450000e0500005050000b2500004010000f2400004030000f0400005000000e2400007530000f230000e030000e04
  | _ => 0
def Z_B (s : ℕ) := bar 93 (Sgen 93 9 xs_B PT_B) NN_B (idxGen NN_B HT_B) id pool_B s
theorem z_B_0 : span (Z_B 0) 0 0 = true := rfl
theorem z_B_1 : span (Z_B 1) 0 0 = true := rfl
theorem z_B_2 : span (Z_B 2) 0 0 = true := rfl
theorem z_B_3 : span (Z_B 3) 0 0 = true := rfl
theorem h_B_4_0 : span (Z_B 4) 1 0 = true := by decide +kernel
theorem z_B_4 : span (Z_B 4) 1 0 = true := h_B_4_0
theorem h_B_5_0 : span (Z_B 5) 12 0 = true := by decide +kernel
theorem h_B_5_12 : span (Z_B 5) 12 12 = true := by decide +kernel
theorem h_B_5_24 : span (Z_B 5) 12 24 = true := by decide +kernel
theorem h_B_5_36 : span (Z_B 5) 12 36 = true := by decide +kernel
theorem h_B_5_48 : span (Z_B 5) 12 48 = true := by decide +kernel
theorem h_B_5_60 : span (Z_B 5) 12 60 = true := by decide +kernel
theorem z_B_5 : span (Z_B 5) 72 0 = true := (@span_join (Z_B 5) 12 0 60 h_B_5_0 (@span_join (Z_B 5) 12 12 48 h_B_5_12 (@span_join (Z_B 5) 12 24 36 h_B_5_24 (@span_join (Z_B 5) 12 36 24 h_B_5_36 (@span_join (Z_B 5) 12 48 12 h_B_5_48 h_B_5_60)))))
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
theorem h_B_6_1044 : span (Z_B 6) 12 1044 = true := by decide +kernel
theorem h_B_6_1056 : span (Z_B 6) 12 1056 = true := by decide +kernel
theorem h_B_6_1068 : span (Z_B 6) 12 1068 = true := by decide +kernel
theorem h_B_6_1080 : span (Z_B 6) 12 1080 = true := by decide +kernel
theorem h_B_6_1092 : span (Z_B 6) 9 1092 = true := by decide +kernel
theorem z_B_6 : span (Z_B 6) 1101 0 = true := (@span_join (Z_B 6) 12 0 1089 h_B_6_0 (@span_join (Z_B 6) 12 12 1077 h_B_6_12 (@span_join (Z_B 6) 12 24 1065 h_B_6_24 (@span_join (Z_B 6) 12 36 1053 h_B_6_36 (@span_join (Z_B 6) 12 48 1041 h_B_6_48 (@span_join (Z_B 6) 12 60 1029 h_B_6_60 (@span_join (Z_B 6) 12 72 1017 h_B_6_72 (@span_join (Z_B 6) 12 84 1005 h_B_6_84 (@span_join (Z_B 6) 12 96 993 h_B_6_96 (@span_join (Z_B 6) 12 108 981 h_B_6_108 (@span_join (Z_B 6) 12 120 969 h_B_6_120 (@span_join (Z_B 6) 12 132 957 h_B_6_132 (@span_join (Z_B 6) 12 144 945 h_B_6_144 (@span_join (Z_B 6) 12 156 933 h_B_6_156 (@span_join (Z_B 6) 12 168 921 h_B_6_168 (@span_join (Z_B 6) 12 180 909 h_B_6_180 (@span_join (Z_B 6) 12 192 897 h_B_6_192 (@span_join (Z_B 6) 12 204 885 h_B_6_204 (@span_join (Z_B 6) 12 216 873 h_B_6_216 (@span_join (Z_B 6) 12 228 861 h_B_6_228 (@span_join (Z_B 6) 12 240 849 h_B_6_240 (@span_join (Z_B 6) 12 252 837 h_B_6_252 (@span_join (Z_B 6) 12 264 825 h_B_6_264 (@span_join (Z_B 6) 12 276 813 h_B_6_276 (@span_join (Z_B 6) 12 288 801 h_B_6_288 (@span_join (Z_B 6) 12 300 789 h_B_6_300 (@span_join (Z_B 6) 12 312 777 h_B_6_312 (@span_join (Z_B 6) 12 324 765 h_B_6_324 (@span_join (Z_B 6) 12 336 753 h_B_6_336 (@span_join (Z_B 6) 12 348 741 h_B_6_348 (@span_join (Z_B 6) 12 360 729 h_B_6_360 (@span_join (Z_B 6) 12 372 717 h_B_6_372 (@span_join (Z_B 6) 12 384 705 h_B_6_384 (@span_join (Z_B 6) 12 396 693 h_B_6_396 (@span_join (Z_B 6) 12 408 681 h_B_6_408 (@span_join (Z_B 6) 12 420 669 h_B_6_420 (@span_join (Z_B 6) 12 432 657 h_B_6_432 (@span_join (Z_B 6) 12 444 645 h_B_6_444 (@span_join (Z_B 6) 12 456 633 h_B_6_456 (@span_join (Z_B 6) 12 468 621 h_B_6_468 (@span_join (Z_B 6) 12 480 609 h_B_6_480 (@span_join (Z_B 6) 12 492 597 h_B_6_492 (@span_join (Z_B 6) 12 504 585 h_B_6_504 (@span_join (Z_B 6) 12 516 573 h_B_6_516 (@span_join (Z_B 6) 12 528 561 h_B_6_528 (@span_join (Z_B 6) 12 540 549 h_B_6_540 (@span_join (Z_B 6) 12 552 537 h_B_6_552 (@span_join (Z_B 6) 12 564 525 h_B_6_564 (@span_join (Z_B 6) 12 576 513 h_B_6_576 (@span_join (Z_B 6) 12 588 501 h_B_6_588 (@span_join (Z_B 6) 12 600 489 h_B_6_600 (@span_join (Z_B 6) 12 612 477 h_B_6_612 (@span_join (Z_B 6) 12 624 465 h_B_6_624 (@span_join (Z_B 6) 12 636 453 h_B_6_636 (@span_join (Z_B 6) 12 648 441 h_B_6_648 (@span_join (Z_B 6) 12 660 429 h_B_6_660 (@span_join (Z_B 6) 12 672 417 h_B_6_672 (@span_join (Z_B 6) 12 684 405 h_B_6_684 (@span_join (Z_B 6) 12 696 393 h_B_6_696 (@span_join (Z_B 6) 12 708 381 h_B_6_708 (@span_join (Z_B 6) 12 720 369 h_B_6_720 (@span_join (Z_B 6) 12 732 357 h_B_6_732 (@span_join (Z_B 6) 12 744 345 h_B_6_744 (@span_join (Z_B 6) 12 756 333 h_B_6_756 (@span_join (Z_B 6) 12 768 321 h_B_6_768 (@span_join (Z_B 6) 12 780 309 h_B_6_780 (@span_join (Z_B 6) 12 792 297 h_B_6_792 (@span_join (Z_B 6) 12 804 285 h_B_6_804 (@span_join (Z_B 6) 12 816 273 h_B_6_816 (@span_join (Z_B 6) 12 828 261 h_B_6_828 (@span_join (Z_B 6) 12 840 249 h_B_6_840 (@span_join (Z_B 6) 12 852 237 h_B_6_852 (@span_join (Z_B 6) 12 864 225 h_B_6_864 (@span_join (Z_B 6) 12 876 213 h_B_6_876 (@span_join (Z_B 6) 12 888 201 h_B_6_888 (@span_join (Z_B 6) 12 900 189 h_B_6_900 (@span_join (Z_B 6) 12 912 177 h_B_6_912 (@span_join (Z_B 6) 12 924 165 h_B_6_924 (@span_join (Z_B 6) 12 936 153 h_B_6_936 (@span_join (Z_B 6) 12 948 141 h_B_6_948 (@span_join (Z_B 6) 12 960 129 h_B_6_960 (@span_join (Z_B 6) 12 972 117 h_B_6_972 (@span_join (Z_B 6) 12 984 105 h_B_6_984 (@span_join (Z_B 6) 12 996 93 h_B_6_996 (@span_join (Z_B 6) 12 1008 81 h_B_6_1008 (@span_join (Z_B 6) 12 1020 69 h_B_6_1020 (@span_join (Z_B 6) 12 1032 57 h_B_6_1032 (@span_join (Z_B 6) 12 1044 45 h_B_6_1044 (@span_join (Z_B 6) 12 1056 33 h_B_6_1056 (@span_join (Z_B 6) 12 1068 21 h_B_6_1068 (@span_join (Z_B 6) 12 1080 9 h_B_6_1080 h_B_6_1092)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
theorem h_B_7_972 : span (Z_B 7) 12 972 = true := by decide +kernel
theorem h_B_7_984 : span (Z_B 7) 10 984 = true := by decide +kernel
theorem z_B_7 : span (Z_B 7) 994 0 = true := (@span_join (Z_B 7) 12 0 982 h_B_7_0 (@span_join (Z_B 7) 12 12 970 h_B_7_12 (@span_join (Z_B 7) 12 24 958 h_B_7_24 (@span_join (Z_B 7) 12 36 946 h_B_7_36 (@span_join (Z_B 7) 12 48 934 h_B_7_48 (@span_join (Z_B 7) 12 60 922 h_B_7_60 (@span_join (Z_B 7) 12 72 910 h_B_7_72 (@span_join (Z_B 7) 12 84 898 h_B_7_84 (@span_join (Z_B 7) 12 96 886 h_B_7_96 (@span_join (Z_B 7) 12 108 874 h_B_7_108 (@span_join (Z_B 7) 12 120 862 h_B_7_120 (@span_join (Z_B 7) 12 132 850 h_B_7_132 (@span_join (Z_B 7) 12 144 838 h_B_7_144 (@span_join (Z_B 7) 12 156 826 h_B_7_156 (@span_join (Z_B 7) 12 168 814 h_B_7_168 (@span_join (Z_B 7) 12 180 802 h_B_7_180 (@span_join (Z_B 7) 12 192 790 h_B_7_192 (@span_join (Z_B 7) 12 204 778 h_B_7_204 (@span_join (Z_B 7) 12 216 766 h_B_7_216 (@span_join (Z_B 7) 12 228 754 h_B_7_228 (@span_join (Z_B 7) 12 240 742 h_B_7_240 (@span_join (Z_B 7) 12 252 730 h_B_7_252 (@span_join (Z_B 7) 12 264 718 h_B_7_264 (@span_join (Z_B 7) 12 276 706 h_B_7_276 (@span_join (Z_B 7) 12 288 694 h_B_7_288 (@span_join (Z_B 7) 12 300 682 h_B_7_300 (@span_join (Z_B 7) 12 312 670 h_B_7_312 (@span_join (Z_B 7) 12 324 658 h_B_7_324 (@span_join (Z_B 7) 12 336 646 h_B_7_336 (@span_join (Z_B 7) 12 348 634 h_B_7_348 (@span_join (Z_B 7) 12 360 622 h_B_7_360 (@span_join (Z_B 7) 12 372 610 h_B_7_372 (@span_join (Z_B 7) 12 384 598 h_B_7_384 (@span_join (Z_B 7) 12 396 586 h_B_7_396 (@span_join (Z_B 7) 12 408 574 h_B_7_408 (@span_join (Z_B 7) 12 420 562 h_B_7_420 (@span_join (Z_B 7) 12 432 550 h_B_7_432 (@span_join (Z_B 7) 12 444 538 h_B_7_444 (@span_join (Z_B 7) 12 456 526 h_B_7_456 (@span_join (Z_B 7) 12 468 514 h_B_7_468 (@span_join (Z_B 7) 12 480 502 h_B_7_480 (@span_join (Z_B 7) 12 492 490 h_B_7_492 (@span_join (Z_B 7) 12 504 478 h_B_7_504 (@span_join (Z_B 7) 12 516 466 h_B_7_516 (@span_join (Z_B 7) 12 528 454 h_B_7_528 (@span_join (Z_B 7) 12 540 442 h_B_7_540 (@span_join (Z_B 7) 12 552 430 h_B_7_552 (@span_join (Z_B 7) 12 564 418 h_B_7_564 (@span_join (Z_B 7) 12 576 406 h_B_7_576 (@span_join (Z_B 7) 12 588 394 h_B_7_588 (@span_join (Z_B 7) 12 600 382 h_B_7_600 (@span_join (Z_B 7) 12 612 370 h_B_7_612 (@span_join (Z_B 7) 12 624 358 h_B_7_624 (@span_join (Z_B 7) 12 636 346 h_B_7_636 (@span_join (Z_B 7) 12 648 334 h_B_7_648 (@span_join (Z_B 7) 12 660 322 h_B_7_660 (@span_join (Z_B 7) 12 672 310 h_B_7_672 (@span_join (Z_B 7) 12 684 298 h_B_7_684 (@span_join (Z_B 7) 12 696 286 h_B_7_696 (@span_join (Z_B 7) 12 708 274 h_B_7_708 (@span_join (Z_B 7) 12 720 262 h_B_7_720 (@span_join (Z_B 7) 12 732 250 h_B_7_732 (@span_join (Z_B 7) 12 744 238 h_B_7_744 (@span_join (Z_B 7) 12 756 226 h_B_7_756 (@span_join (Z_B 7) 12 768 214 h_B_7_768 (@span_join (Z_B 7) 12 780 202 h_B_7_780 (@span_join (Z_B 7) 12 792 190 h_B_7_792 (@span_join (Z_B 7) 12 804 178 h_B_7_804 (@span_join (Z_B 7) 12 816 166 h_B_7_816 (@span_join (Z_B 7) 12 828 154 h_B_7_828 (@span_join (Z_B 7) 12 840 142 h_B_7_840 (@span_join (Z_B 7) 12 852 130 h_B_7_852 (@span_join (Z_B 7) 12 864 118 h_B_7_864 (@span_join (Z_B 7) 12 876 106 h_B_7_876 (@span_join (Z_B 7) 12 888 94 h_B_7_888 (@span_join (Z_B 7) 12 900 82 h_B_7_900 (@span_join (Z_B 7) 12 912 70 h_B_7_912 (@span_join (Z_B 7) 12 924 58 h_B_7_924 (@span_join (Z_B 7) 12 936 46 h_B_7_936 (@span_join (Z_B 7) 12 948 34 h_B_7_948 (@span_join (Z_B 7) 12 960 22 h_B_7_960 (@span_join (Z_B 7) 12 972 10 h_B_7_972 h_B_7_984))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_8_0 : span (Z_B 8) 12 0 = true := by decide +kernel
theorem h_B_8_12 : span (Z_B 8) 12 12 = true := by decide +kernel
theorem h_B_8_24 : span (Z_B 8) 12 24 = true := by decide +kernel
theorem h_B_8_36 : span (Z_B 8) 12 36 = true := by decide +kernel
theorem h_B_8_48 : span (Z_B 8) 5 48 = true := by decide +kernel
theorem z_B_8 : span (Z_B 8) 53 0 = true := (@span_join (Z_B 8) 12 0 41 h_B_8_0 (@span_join (Z_B 8) 12 12 29 h_B_8_12 (@span_join (Z_B 8) 12 24 17 h_B_8_24 (@span_join (Z_B 8) 12 36 5 h_B_8_36 h_B_8_48))))
theorem h_B_9_0 : span (Z_B 9) 1 0 = true := by decide +kernel
theorem z_B_9 : span (Z_B 9) 1 0 = true := h_B_9_0
theorem base_B : ∀ s : ℕ, HasCircuitSize 6 f_B s → 10 ≤ s := by
  refine prove_base 6 93 9 f_B rows_B xs_B pool_B NN_B HT_B PT_B
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (5 : ℕ).testBit i.val, by decide +kernel⟩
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

lemma lo_0 (t : Nat) (h : HasCircuitSize 6 (tableFn 18369895808707132128) t) : 10 ≤ t := by
  let r : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  have eq : (fun x : Fin 6 → Bool => tableFn 18369895808707132128 (x ∘ r)) = (fun x : Fin 6 → Bool => (18369895808707132128 : ℕ).testBit (tableIndex x)) := by decide +kernel
  have mapped := yn r (tableFn 18369895808707132128) t h
  rw [eq] at mapped
  exact Leaf927.base_B t mapped

def witnessCirc : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [13, 14]⟩], 15⟩

lemma upper : HasCircuitSize 6 (tableFn 18369895808707132128) 10 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = (tableFn 18369895808707132128) :=
    equalSix (by decide)
  exact congrFun eq

end PEqualNP.Outside.V_meta_77051__k10

theorem PEqualNP.Outside.V_meta_77051__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808707132128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808707132128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77051__k10.upper, PEqualNP.Outside.V_meta_77051__k10.lo_0⟩
