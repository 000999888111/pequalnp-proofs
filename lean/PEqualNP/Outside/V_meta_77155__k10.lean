import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77155__k10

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

def f_B : BFn 6 := fun x => (16755792534021636096 : ℕ).testBit (tableIndex x)
def rows_B : List ℕ := [58, 33, 11, 7, 46, 22, 60, 53, 27, 34, 57, 13, 13, 60, 7, 19, 30, 21, 46, 45, 11, 54, 7, 54, 53, 58, 19, 30, 57, 57, 14, 3, 30, 28, 57, 46, 45, 57, 7, 27, 27, 53, 21, 38, 11, 19, 27, 27, 30, 45, 54, 1, 2, 3, 3, 3, 3, 3, 5, 5, 5, 6, 6, 9, 10, 12, 25, 37, 37, 38, 42, 45, 45, 46, 50, 53, 53, 54, 57, 58, 60, 59, 35, 15, 39, 62, 23, 62, 61, 59, 35, 61, 29, 15, 61, 15, 23, 62, 23, 15, 35, 35, 62, 23, 35, 51, 62, 35, 23, 43, 29, 15, 35, 15, 29, 51, 35, 15, 59, 35, 29, 35, 39, 29, 35, 43, 51, 15, 23, 29, 29, 23, 35, 35, 15, 23, 39, 43, 51, 15, 23, 29, 15, 23, 15, 15, 15, 29, 35, 39, 39, 35, 39, 61, 43, 35, 23, 29, 51, 35, 35, 29]
def pool_B : List ℕ := [0x440b00c5614c5c, 0x101000c5215855, 0x541000c5214c55, 0x100085214c55, 0x180402c5c14c55, 0x2c030445c15853, 0x241f0405515852, 0x1003c5215855, 0x440302c5c14c56, 0x540400c5614c55, 0x2c020285217053, 0x440304c5217056, 0x24030405514c52, 0x2c0301c5217053, 0x24020405514c52, 0x240f0405514c52, 0x14030105514c56, 0x241f0405514c52, 0x78030545515853, 0x101000c5415855, 0x541000c5414c55, 0x840b0105514c5c, 0x1003c6915855, 0x181501c5c14c55, 0x180404c5c14c55, 0x181501c5c15855, 0x100086d14c55, 0x78020005514853, 0x1000c5214c55, 0x1000c5215855]
def xs_B : List ℕ := [0x3fffffffffffffbbdff5e599c9feaf7f4b55add8e, 0x1ddf7dff9f6fbbfffa6fea66163f5f9c9cef5c33d, 0x2336ff9cf8d26d4cff9f93bba7c070e5b49ef78f8, 0x2260f6a46a966e44afbabc3c78003d1bf7a1d3d55, 0x27208b48f494c56c75be3fc040005e7a73fa3a5e1, 0x1cff0073076d92f724fb7fff800060a3c33ac26d3]
def NN_B : ℕ → ℕ
  | 5 => 198
  | 6 => 1268
  | 7 => 964
  | 8 => 52
  | 9 => 1
  | _ => 0
def HT_B : ℕ → ℕ
  | 5 => 0xff20defcfe04f6acfd8609e6fca0c85efc6cd624f88e0ae1f7ef94c8f632be4df5cbf091f48e4a43f47014e6f1fe5a7ef13ad02bee05bb6aedf27b62ed8d8fcaecd86335e8d040e2e78d340be6c02754e4d39578e499ef5ee3ad3778e12f7152e0098eb0de8c86e6ddd5dd50ddaa0429dda978ccdc49018ddb8a6e51d9bfba9dd85fa1e0d47ca3c3d39d6955d373feaad360bb73d31d8d81d2dd3581d22ae53dd20ae95bcff8ccb2cebb2664cdac4449cd9a1ea7cd43f256cc9ab804cbb335d0ca5ebb85c4f65c4bc2a30be4c2450526c09779bcbeb38fa1bd7c53b9bd31708abd0942aabcd4b9cfbc606b69bb698af4babb93debaa23dd5ba6950d6b8f208edb7d89439b649cdfbb4d2afbcae82fb46add88d35a8cfc371a793d6bda6c79425a69ffd88a3272c85a250241fa1ed3e559fe7ee529d70f5539d159df29c6cfa4699551a379877eb389537243c950db991945f632c9305411b90a9f487907410978eff8bdd8e2b34758ca97c1e89e566a689959bc38920da5088056956849d19ea83dec00d83dbc8fe81c0b2de809d594c7fa1ee957f1a33047e6985ce7d7a91b57cfc3af17c39c00d7854e6d277c7ce347543b31974c541ab73e49cd773b4b8797311cff872f6db36729f864271f6108471f5e7a870de4b0e70b68364701c0a876d321d3c6cde70036b25cadb6a162a4c67866d7a660b701763f3b1c76386f93c5e43630f5dd052005cfdbfa15c50357e5b0b1ee9591685805787244955f91e1355c529435559deee54e087105424f08a531659955281c2f34f2cf9e84d3eac194ceafee04c22c3c94b6ea0cd4a76d8914a2ce97249dcb6f848c2e0c3480931914764efa6449b9ec44489113842b6f7bd420c4b1b40bf40553dd3f8a734ed15ed33cc507133a2e5c632d65a043163d5ec2fc969842facc2942ec52c602e5f33282ce2f9e92ca55db12bd3a8b325f42883256429402273ec4221dbfc932191cbc71d94ec2d1cebf7931c39273c1c0708a919db2e841825ffbb14965a9413d8df4e11c7009110e319dd10b3fc140df92c920dcfc1e70c934b380a0f210f08feaa8d0682b271060084d405cce3e5048d60860463f5db021c2571
  | 6 => 0xffea73e3ff2056edfef69aaefecfc3fffea49692fe0a289efdebdc95fdd9163ffdb78944fd86d337fd64d9e3fd3325fefcee404efcd6dbd6fc3d4ab2fbe55a3cfb575352fb2b86a3fa6a4372fa2fa627f9e8eaf0f9d52226f9badd2ff9b2baf2f99dc00df99239caf9879679f9382181f8c3d503f88e0ae1f86a9085f80cff4af8090c89f7c787acf7ae3508f7707ab2f74cd600f7207f62f70d8f25f6d730c4f6b9d11cf6b74472f6b323e0f6ad14bdf68df7f5f5cc758df5a5fa75f56eb770f56d0d76f56c3b18f5621515f52cf559f5241b46f52394aaf4f93accf4e0509ef49f3488f49eef2cf4995a23f48e4a43f47c5dcff45bf7def4126e0ef3b30770f380e37cf329d4f2f2c5e814f274bb3bf1c24681f1b37faaf14395acf0ce885ef0ce21f0f09759a5f08b6204f069fa7df0583ec5f031f401efbfa34befa57a06ee56b1b1ee531ed8ee4e8bccedfe2a42edca6026ed9345a9ed8edf2fed6456b7ed5904d6ed4de8e3eccf4513eca2b217ec89d5e7ec815d21ec708e23ec57f276ec44af3febecc425ebcb8f41eb263f10eb0ed909eb0dba1feaeedd27eaa68851ea49a2fce9d2f4d7e99b5c0ce97ce38ee9746ca1e957c5b1e8b9f16ce8b484a8e841ee7ee83fe864e80a3645e7bbd5a1e75f6adfe7132440e6c2dac3e66032a6e65060cee6332a71e627e622e5f074f4e58af74fe587bc4be57eabd0e55309dde54b951ee4bedea5e4975060e497299ce44702a9e41ef42ae3bde449e382f1f1e378617ce35a0e40e34b8545e32dcee7e2f7bd49e2e24130e28f18bce2584030e24d243de23c03cce1c7c941e1c3a796e1a3ba28e12898d2e127a55de106a714e0dc09c7e0364699e014dabedfb9d220df95c60ddf8c41badf56981bdf53a233df22d518dec404b1de439190de2a6d41dde061ffdddafa05ddda5017ddab365edcf3a441dc995894dc729c98dc36b7f3dc1eef5fdbe169e2db86ffb0db3ccee4db1f44cddafb0d93dad4d112dab5bf1ada8c81ecda80cdaada175004d94406b2d91b6f88d904b926d8de219dd89304cfd8562a76d81655d7d7f475ecd76d483cd6c022f4d6be054bd69f468fd66bcbc6d6453036d5e4700ed5c4f921d5b8ad9bd5859e06d56724bad5445f35d4e07617d4adaceed48a6ab3d467066cd458d6d7d45429dbd3cb21e4d3b3cc43d3931600d38631a1d362e06ad34d44a2d2eda134d2953f5cd26d30c7d2607d1fd1e7755fd1d8a95cd1d5fcb9d1d102d8d137c96cd0fcd4c5d0e42093d0a7e008d075bc14cfd29920cfbf6307cf8ef136cf772b65cf6a4d0ecf44afb7cf2dc1c7ceef0611cee85947cecbcb4dceacafb9ce963650ce8b1a5dce7ef6cdce5d52dfce415db1ce1e400fce09bdb2cdb85afacdb6a388cd348ce4cd1bded1cce9f3a3ccc4c72acc7f0208cc642969cc451655cb949af0cb4da054cad88d86ca5a7cf4c9ffda61c93e649cc8622a9bc77ac504c76917bac734c126c72a0626c6c05ad5c62bde94c611e446c5d481dac5803aacc52847d3c5156ba2c489011cc4827cbfc46afcecc42496f0c3c8382dc3ba242cc32b0fffc30d51f0c30916abc2bdfc18c2b4c99dc2a9c1e6c2a9adaac27b189ec21decfac1b3b73dc141f263c13f4e74c0cfc36bc0911e65c077ca89c0697ee6c06262a9c0430f35bfab87f1bfa0d68abf9bd312bf83f154bf7fe5febf795eeebf41fcd5bf1674b9bedf859ebed41010bec4a917bec1eb43beab26e7bea59b81be818f6ebe4bd04bbe1c7df5be0ef8f8bdf7c47ebdd68a0ebdafce12bd5c20d9bce42dc8bcd78c7dbcc46f7ebc4a4eedbb8aff3fbb54817ebad44f72bad13221ba681d5aba58a102ba2a36eaba11c2acba0b0e2eb98f3abab8cbe21eb8b5ad8fb8a74a0cb88993aeb87a9253b849d2dbb7e1b882b7b15135b774c721b7310d08b7208062b7021f38b6ba5c54b6a772c7b654e91fb64bcb80b617d946b60786fab5f991beb5dfa6e5b5c7dfc0b5bd08a3b560f0b2b550ee12b501aaf5b4df8c1cb4df1ecfb4a6d2a4b3ef8f41b3ccb5a4b3cae955b3941f27b3730d82b36b065cb367fc46b336d44bb3331bf7b303c122b2742e93b246eedfb23d4574b2390e03b214caebb1edd653b19a245db15bdf04b0f27184b0e79b1ab0e14764b0c11704b0b45cdfb001a199afe846b3afddc16faf8cd563af76f3b3af69061faf664b1aaf470ccbaeb90ebeaeb87519ae85b2f8ae74049bae612ea8ae1b1808adf1ad5dade4252cadbff221adb66392ad6c44e8ad4ceda1ad35e876ad0db98bac70e64baba95da0ab7ff2f5ab76cf2fab5b16feaa8b9be0aa81de70aa488938aa15bd53a98d9085a97df9d8a9580463a9464655a90a3d83a8950850a81520aaa81087b0a7e37fa9a7ce1b66a7cd661ea7bdf593a793d6bda72b203da70f2841a6ecd85ba6e58376a6208a87a5cb748ea58d6feaa519e6eca51924d6a50569a7a4cc2006a4c711e0a483c332a4684179a4013503a3fb2d92a3f1fb17a3e6df24a3e4babfa3c53df3a3a7bf5ba395b292a38513efa379ee72a374ca7da37027faa321c450a2c95a72a250fe3ca216d960a1d06deba1b4fc03a1a5e86fa18040afa15c42e3a1197de9a0f05302a0c09283a02bc62ba011c5f69fe2ccfb9fde55a89fbb8ccc9f77a70c9f7112179f59af6f9efc4e579ed137f49e84e4ff9e7e989a9e52c10b9de89f0f9d9791ac9d57ec209d1857949c97333e9c84186b9c3e69d69bcaa1559ba54ed49b712a0f9b4a83669b483fa89aa4a6aa9a920e829a50f9719a3be6aa9a2a5ad09a221b4c99c6c1b399551a3798d40ea098b84ccf9885e2619863e72c98495a16983f50b2982765ff980586ad97c095c99798a095978cb8089758022e9755074b97547bee974d799a974d1e7096d3799696885d5b9651fabf95f752c595cc196b95a222ec9593cc45956e5bf59565fe8295332dfe951db3d99512533694fc9b5194e5497e944e21439437ea4f9406ebae93763f7d936abdbf936781b89314b4b69305411b92faeddb92c24302928ae0e992848227925578fa915fcd219122e1439105080090b3638690a63799909c9008907dc7c8905c7aed8fbb7e5a8f9162718f90bc348f80c8928f7ea4eb8f1dc1078f1a2e2e8eee128b8eed6afa8e54cf808e27a6e58e1a16358da935778d60f64b8d1f01cc8d07910a8ce902138cc890a38bf982ec8bb5ec7d8bafa6aa8b73b2498b1975138ad9db748a8377cf8a1dcd7089df521e89bb6b4589a3cfd48995e240896da7d1896c74f5890a97988908fdd488fe676a88c3c10d88b82c87887e8ee0884268b987e33fb387cff35a87601eb1875dbc018757476b8736e249872a0e5386eb39c5869434ad8689365285d54168858fd2f3857a9531855e38f2852fc786852422c684fde52884e0739884c4cae684b1fbf784a2d192846869498414d3858409bea783f00d1383d696b58373227683540ada82ceafde82c6537b82be88ce82ae49a182697e528253107e8231172a820d8db18209cfe481efa82881c0b2de81a3191d8171241e8150cbd8812a7e23811319d5810ab56380f8be4680dbb7bc805942178012e1ba7ff850af7fb2411d7f9f5b647f58bbda7f4f28937f4a782d7f38e3fb7eb534a27ea15f6d7e2e11247d96b8327d7f890b7cd7a5937c6aed087c43b5817c36da077c31eca97bf008487be1d8247b161eca7a8553cf7a427cde79f932a079e868ed79658c6079649779794c2a44792a30f0790c271b78f1775978ec887178d6686678b28a3e7854e6d2783d18407832f68277a0b57f778514a177338c8b772756db76fa044e76eb56ab76b445cc768c84a3767fbcf175f3270f75cfeef775aa6b15759a79337585d55f7534294a752671e875148e1674f424be74dcea5e74ccd6de74900a17745a25567429efc073e0a9c673b071b773ae85d273aac90b73642ee9734fd1b6732131a77311cff872a4c6aa725b1c767254422071fa794c71f5e7a87183975b716218e6713efae370f5a95470a65f6970791c86706b1815702e0333702d8579702a9c746faf689d6f92daa36f9200fa6f91a9876f7de0136f48444e6f02f76a6ea747bb6e9820f96de4f7df6dd9dbec6dc47adc6d36b4666d0c25ab6cecf7ba6c73ae626c6b57776c67928c6c4d19be6c2545246c170cee6b8705966b4328166af89cbf6aa9a66f6a10a52a69e0f68e691f92eb691a471b691922cf68c17a89689506966881aba168680924682dfe6867c3c6f367785067666cf9006660ccc7664abb8566265f0d6601fc60652a7e916506b79564c10ac964b30a5c645f1d9a64529499640c2e3f6402f32d63ef125f63e8476663d533c863b0944763a76507639041f86310dd3e627ac693627700166265be356247a2ad62333f156228269362126b6161fac66861a6d48f615547b36149f5d2613ed9df613c45bf61349c2b6099b5d66067e5e0604b00aa6048e3725fd542f95fa225095f9aa84f5f54dc125f18e2c15efeab1b5eeea93e5e76b46a5ded96de5d80e6fb5ce0e1d25cd22fa75ca35e875c9588675c7fec9f5c3a69d25c2762ff5bfb27415bcc463e5baddfa85b863a6e5aeb204e5adce56a5a564a1059e165f059dc2717597c8d7859702487594b464a593ce694587112305837f3a558288825582218425821d77c573c7641571ebfe356e79c8f56d3382156cce8e556c0a11456b7ec73568eef165663a3625657851c55de808155dca71155b05dda55a51f4455749e9e54deeb2454c742ed54c3734f54874109545d0bf553b04e82537125c05314209352e0258452df665f52cbc6c9525a45b25222ee5a51a856ba511832cc50d98a0850a0a760508575c850313c6c4feef9934fd478434f54eb554f3a1f084eb8bcb34ea29a7e4e8701774e7d72e84dd109b94dc526494d877c7b4d6296f54d552f5d4d1f750c4cb0443d4c86d9924c8059904bfb475d4bf771e34bb7b8b44b062fdc4b047ff04b01bae14af9e2c94ab4aa8a4a54f7a94a2b8cfe49c6208349bedd1b498983e34925b1ac49175f3e48a0ef4b489f9167488636c3486d23e14806b80d47dcfaf547ade545479f69b84779562e4764efa6472a348546bdddad46985b8e4678c303461a1d3745fe3c4345f1a37045c6edb5459c8d774589c7fa451b356b44edc5c1448485cd444c2345442939b443d24dec43cd195443be3659439069c84345e36643180d9243112e4142c1e2b74292792d428be9d24287274c427c0b59418614ec4111652740d7d9c940bc7ca9409a835540490e99403f97c3402bdab84025f4033fd5232f3f857f373eede6ea3ed81c4f3e9aec013e99af2a3e481d0c3e080c263df5c44b3d89c32f3d7c823f3d2a32a33b76d1f33b6bb6003b540d6b3adf522e3a75bf9339f0c43439c5729b39a865613979e7123975251f396f15e53957d527393e70a5392b873c392af68238f7f396389ada2d3894aad03884059a3879a7bb385bf15d385bede8383becd7381488f037f87ee837b1e4c83777161a3759f56a37291b17372594d736b4d8f036a25e2b369ab2e2367417523600a15435fcbcbe35c3aaa73555555e3547954734fde9d0343f664e33cc507133a2e5c63391c786338a0c9a3376f93f336813463357e8a6331c885033118b9f32ece66e329c17e3328c2f68322f9990322691e33203ee4231ffe9f431da8397318e58c431695262314b9c0431367af230b4c7d23010440c2feca22c2fd85b892f83d9862f2742e72ebe83e32e7044cd2e25e8692e1b64b42e1716822e00b68b2dfe65102ded75b72dc40b0c2d7a4e602ccd71e32cbcd31a2ca3a40c2ca1de582c4361562c3e8cd02c223bd32c0be5fe2bca9bd52bc696b12aea754b2ac208c62aaaf45d2aa641f92a894e302a6186862a31f7c029dcc2e129dbfd2a29c70da9298c842e292c40c72909780f28aa4f092852d42a27f5dc152758ed4226dd205e26bf5b8626b3b5b326b37fc526a208692689732526651f8f25ab2e992568e4f02495e3cf243675082409d2fb23859824235c2d792359f71b234342fa2337fdc72331c460231cbf4222f314db22a9ffba2273ec4222661de62242bda62224296721e29e5921dea69a2186401320feaa8720dcb13320c2b0b120ab8a1320561cf7204eb326204a47a72034a4771ffd05201fdab0ec1fa8460a1f8751c51f70e3f11f66a63d1f3e82fd1f0df6d21edeb4141eaa7f1b1e1bf7371e12b03f1dfd99c61d9eb4e91d4cf9761d30b52d1cb4036d1ca8e77a1c2be4671be6e6c41bb9e65b1b7e0cf41b75e1fe1b5e86251b49637b1b0d4b551b00193d1afc7a031a9d6b0719bcc18e19b25b5819991f62198af506191093b118dbbe5018d7290718bc7b0f18a4cca91873e69517d7e45c17b340851786a38e16e8ea7d16bc6f9416764bb91669fdb7162d0ec415fb38a015ca7a4e159472b71550c9f5154591e0152b56fa14b6220b148f441814898f2e143e0b96143827da142b3e3f13d9495d13d8df4e13620313133d1b6e130dd3c312bf06601288ca091275d5fb1243b20712107d1f1132276b1106b67f10d3d9ef10c78f03109d72f20fd7b3a50fa166a80f702c650f6319e30f3de8050f2137620eb538340e9662670e621f870e1c9cba0e130c480dfa04940dcff3ac0dbea3a70daaf4d50d2ea1e20ce648240cc8f4040caf7cfa0c436bad0c2cc6150bc190a70bb7bfb40b8e6ca50b61c0970ae24e4f0ab11a250aaf92b00a8448780a197e4d09e81f1909769b0f097268f5093eed5e093220f508feaa8d089c670f08961ebc0884e0790852c48a0843f2a3083f123f083eb24607a251090736485e06f0f8e506e9af3b06960202067c7f55066740810658f32805ee970205dff5ff05bc570605b4fb5805ab8704056c08d305332ace0519a3ef04f5f8fc04c53c9704c48df604aedec504ae4ba404972895049223b2047bf46104752f410414417c0393012e0381ad30033b2f49031fcfd3030eb20302fa65b402fa4e6b02ef35e902a0d8c3029aac6802849043026de3e502516426024818ff0245c07c023bdc01021c257101b434b30185c9630151e7470126609c011b0ebb010ff2c800e5778400ae156b0091fbb00069345f0067d8d70066178e0053c342
  | 7 => 0xffea73e3ff479094ff3dd6ccfefef6fffef56060fedea03cfe97441afe96a479fe2f88eafe2211b4fe18187efdc3543dfd86d337fce0b80cfc6ce5d4fc3b57e5fbc6c520fb87732cfb7097bdfb311809fafee0dafaf12a87fac69f30fabc3edcfa87adf4fa5f0087fa1281d0f9ea9ae0f9d7ccb0f97fff1ef8b38ab2f8a39446f83795fff8140944f808245df7c787acf7c1a362f7a0c768f789e493f71a8542f6b74472f5f2370ff5b5e384f5621515f55e8e28f52bacb9f4b16855f489e37ef399b2e6f37075b8f329d4f2f324ea2ff2cb1a59f2a9b12cf23fadedf1ff082af1e4e7fff1b06d91f1a33559f16aa989f157e99ef1454136f13e6652f104f887f0cea750efbfa34befa3bb96eecea5f5eea8ecedee9570b1ee6ec2fcede83b74edc69e70ed4de8e3ed3ccaa3ed366be1ecaac01aec373285ec12d84cebe7dde9ebd58899ebd19500ebb232a5eb8586b4eb3ced1feae17e0feadb1f4dead53a3aeabc9d28ea73d02cea287ca9e9be51f7e99ffc45e99b5c0ce988deb5e97e02f1e958592ce8c06191e8be377de8874c71e84e40dae828a383e7d2f9dde76f0e29e744afb1e6edb17ee6c2ff7ee6634229e6632d9be64ea729e606adcee5b6e91be58f63bae5690397e55309dde4975060e46f91afe45b26efe4514516e41ef42ae382f1f1e36a1641e31d6067e2e3ce2de1fdd747e1f7abf1e1c3ff63e1ba8fc2e1809025e1461e67e127a55de10ec9ade04d0b86dfd3d5f3dfafcee2df78eafedf5f432edef5ab50de642e78ddd88bbadd54824edd073096dcd42a8bdc91ff70dc729c98dc26bccbdc1eef5fdb8da176db24ed7bdad366d1daaa3a69da7b63acda69df58da568d30da38b4bcda175004d9e93f48d9a8083dd91be70ed91b6f88d8c3809ad8b8f9efd8992c36d85ba8c0d84eedd5d83172c5d7c6fa54d7c44cecd7a89ce3d6dbb84ad66672c9d64172eed5a8634ad4f37b51d458d6d7d417761ad406b4cad3d3744ad3931600d33c39a4d3269d80d29074a8d23f3769d1bc2986d0d0b160d01cbb26cf772b65cf60d294cf5a7c94cf51dde3cf4a3711cf3f75d4cedbc3e5cec0141ace79fc1dce739d5bcdc37fe8cdc3129bcd2e1773ccee67ebcc74e843cc6a097dcc5babffcc2be44bcbb3471ecb3bfe26cadd2dbfcad88d86ca9442d9c9ed4fb1c9d66550c95f998dc9323f21c9102b57c90f43a9c8cc3a7fc88bc5a6c864b2ebc809cdfcc769a6c4c7634802c6a105fdc65a8017c6307912c5ee6ecac5dc4b3bc58c40dcc53b720ec4a747bbc482dd04c42f4b95c3ccd866c3932236c346f050c334dd6bc32b0fffc2a9adaac253171bc2468685c183372ac1560f23c0ed005cc0eba3bcc0e14b7bc098b1e6c077ca89c0338426c030ff01c0206c66c0033d4fbf565ad8bf3292d1beaf685abea59b81be880310be6f9113be59c5c5be594ec1be26f77ebe1c7df5bdbf4499bdafce12bd96f262bd1158f2bcfd49a1bcd98a5ebcd7463dbccad2f0bcc8ae8bbcc4551bbc541bc6bb21ec82badd9b4cba690887ba64347bba591888ba0b0e2eb9dcab03b9bbe4a4b91aeb50b8cd4e6cb8c8b785b899a21fb842abffb7b52bc0b765f39db7477221b7021f38b62b45d1b613c9eeb554a794b4ec258db45acb29b42f0ec0b42e7732b42b04cbb3e3e0f4b385fea0b3517f91b2390e03b1b8026cb19c409bb0c0d324b031123cb02f2b98af792ca7af69061faf628ebfae91617fae524fc1ae49f24eae44523bae033b5fadbd7130adb66392acd2ae12aca39664ac41336fabf8a882abe5f041abc23790ab6ed4b5ab6875f3aa531b99a9c8f720a9a6f7b4a98aa3ada98479d3a9507d28a9464655a869c465a85e6fe2a801b4d3a7fe21faa7d20657a793d6bda77de426a71b33e0a66c6252a6208a87a5f3ffc8a5cb748ea5bc6af1a5988039a48421caa4780a3da418f483a4013503a3fceb06a3a18ad1a3856841a374ca7da2b8a1c7a21cbda9a216d960a1ecf1a0a1b4fc03a19c2053a170b5a0a068cc1ca04e7731a00e021f9fbb8ccc9f7828799f224dd29f0eefb59f06afcd9eda6d939e67bd629e0186959df32a9d9de1d8f49dc077b29d73cc719c8d44529ba084df9b72cc639b5019d89b4ebd4a9b37044a9b187fdd9b01f3669b0095289ad39bf49aa4a6aa9a870ce99a1c9f6199e2179099d91b2f99c01e3c98a7ae059884a39b982765ff96f1313c96c0f43696637cd7964c61719630667f9563044d955b6fc794a8e07f942bd0cc93592a009346948a92d9721592d7ee42928e2273928486879249802c920bdf2491e750c091d0211391744e42914a860f9104fe9b90eb47f690785b3e9069086d903ae12690131fde8f32971e8f30a1288eed6afa8ed209b08e8526b98e54cf808df566e68d3e19228d2508cb8d0de38c8d0784ca8c8c6d518c7d67a98bf982ec8b870a988b83ac7e8ae2cc8e8ad9db748aa5b3828a3120bd8a2f273589bb6b4589b5dfbb89b435628971152e893ee4fa893b53748915503088fdf67088c85bbf88935c698876ce6f88759d5387ac632b87558dc687542fea8731314286f5af9b86bdcfb8864a68d1861c97eb85f0197785b53bb78560bb9e85582bb384fa413284c4cae6849a63078478dd0f84628324844f06dd840d28c583aadd8383540ada833b2f2a8329944b8304bde482fcdf1f8253107e820d8db1819cf8368178fa6280a97150808aae4f804214ba7fda61d57fa6cb5a7f80e7cb7f2b3dce7eb0fdeb7ea4e65e7e0e17337ceb0f0a7c7435c47c43b5817c10cd6e7bb2ca9f7b4e5bfb7af65f2d7a22cdab79e4df7f79bfe08c794bd9ac79457aea78e12d0878d518a178cde0f178204b3a78034f1177c7811777a0a892777641df76eb56ab7672945d766f72a07653ddf075af0b4e75797c337546802075411d72752ecf877493f29c7483c6047472d285745a255673fc68c173e88f03739650b1733a3ddc72d48a267291c3277260814470fc49a670465c717021289a6ff0c7fc6fd88e6c6fc8bec76f9200fa6f79254a6f72e2e26f48444e6f32d9216ee21b836e8a8f3e6e7b4a9c6dd9dbec6dab36b96d7370ab6d70f01a6cb162a86c8f5a256c4f58a46c42ad276c1179bd6bc343a86bbeddeb6b9f880b6b6b9a646b15a3866a8c4a8669296f0e68b4eec76892bf406881aba1685cde8f67fb0132677db149676af543676166b46721ba606717480a66955d2d6596a5ed65413d17653632326535b46065061a2064c10ac96475fa56646a75426441ef5e63f5868d63ec48d663b094476318093962dae59e62aa144f61e83218618269e76168f8b5615547b36149f5d2613ed9df60eaabd96048e37260268523600178495f8ce5845f8507d45f7677b05f4b48ad5f2dde1b5f03e9bd5efeab1b5ec62b365ec249585e6d6b2e5e46ff9a5d8fbde15d71e3265d70d13f5d69da865d319a055d3017115d1b2b1c5cd291875c956e045c6adea25bfc015e5bdc38395ba5d6835b8d20e85b5fff255b5f59da5b4e04475a0b126b5905ed445904b291583af3545837f3a557d83235573c7641571ebfe357188b0a56ffe4b656d9b817566fb2f3557e742755741412555c42835508e12e549ad4af5486efab547a527c544fa9cc5428a89953e8af495369dbfa52fabd1252c49a1f524d275b52302b32520eea4e51789e9c514bcec8511fe0a350f82192503de936500170744f55ff594ec457cd4eae21944ea79e734ea13fb14e94525c4e7d72e84d9ec9ba4d8c86a94cdc70924cd9a7364cb510b94cb0443d4ca0aafd4c86d9924c690b394c35e40b4c2f85494c007c1c4be119c14b7023344b306d6c4b0be2414b0ad0154a8123fe4a5763c54a1d00c749e6adcd4979d4a448f371ad48d36424489e982e489915ad486195d047fc1731479dcc3b473bf49f469229454683eb55467363ac45c5fabf45bf969d458797d844efd9ca44edc5c144d4ea114449232643e66841438a35c5437862784356812a4342cedf42b59aba42ad91a042ab69d0429ed7ca4287274c427c0b5942632fa941ed6bdb418e42d5417f6e0441465b0a4136c7f6411aa2b240e1e56b40b3a92a406b0f9540035cb03fb93e423f857f373f630e533ea8e84a3d942aef3d44e55a3d315bda3d23301d3cdd38813c9d309f3c8fc14b3c79b3003c698bf03c55a3e73c4021453be66d513b95b8503b6bb6003b3b78403ab26fcd39fa575339c1f33039afb1df39a353d1398b20bd395aba3c393e471d38f30757388a8fdc3878c6ee385bede83854d7bd3754654b3714f3c036ffeb0336c3fb96369ab2e235deb774358cdb46358249ea35521a9134a4a2a13479f9683391c7863317ad7333108f82329c17e331ffe9f431daed6931b869a9316d1a77312cc0d730d3b5b430a5ac7a30871946304ba24230497427303787c5300189472f4785992f3ec6ea2eb1b87c2e81ab2b2e25e8692d0f320b2cbcd31a2cb73c4f2c8a931b2be250992ba2fa2c2b94953f2a2f46872a1c36cd29f699762982db7a28f133ee28bba771285e519b27c0ea39278ffb012784df0e2758ed422726a6af270fa43126df87f426a8197f268ee8a1268a76bf26651f8f261295ae2607f7e6259370c625908b13254008c12529449c24b6bd0e24b1c42024843fe623683c442359f71b2337fdc722d5d6cd22a9ffba2256778c224d2850224009b8221f16e521f6c2ca21e29e59219194ec2188337b2151d64120feaa872032246b1faadb1d1fa8460a1f70e3f11f55a3931f3648581e2f28eb1ddf301c1dd6d7d71da881c21d92d5611d827b701d5fe82d1d5995181d5268291cf835481bf2a5cf1bde42371bd329b51bbd6e831b31b20c1b00193d1aa58b5e19f3e69419920937194d282b194bcca31939237e192be58918b245f1189ef9da1786a38e178391751776593d16dd0eef16d5446616828008164b20ce16408b89163e363e15d2341f151b0ca914de903a13649ccf1362031313133ece12f8140012ccdec112c577e91275d5fb1243b207122b7ce6121c15521215b69011673abc10ad73cc107b4fd80f9175db0f91088e0f618dbd0f13cced0e89ee460e5101470e4aa2850e130c480e080f170dc7c4950d9d81dd0d5300ff0d4209030d3629470cf661df0ceb32040c8b28a60c5f278c0bcc1dc20ba45b430b93008e0b5968470b24865a0ab432e90aa762c30a1d263c09d26e21094c60c30937b3fa08cd2c7b08896dd7084960f0074a1afc07327f9d06b76f3c0631dcb405eef59a05e2de0d0544fb8305074b1b04f5f8fc04eece6804dceffa04af831204972895047e4ce5046dcd86044912ee042bd2220381ad30037123a50323881a026fdf520245c07c01d0858e016f55e50151e747010ff2c800c4058600b6162000b56d18007d5e4d0073fcdc0045416300435eb0
  | 8 => 0xffea73e3fe96a479fe2211b4f1ff082aed3ccaa3ed366be1e99ffc45e382f1f1e36a1641dfafcee2dc729c98d417761ac88bc5a6c346f050c077ca89bcc4551bb7477221a4780a3da216d9609d73cc7198a7ae059346948a8e54cf808d3e192287558dc686bdcfb885582bb38304bde47e0e17337a22cdab78cde0f16d70f01a676166b46536323263b09447613ed9df5f7677b05f2dde1b5ec62b365b5fff254ec457cd4a5763c53c55a3e72c8a931b2a1c36cd24b1c4202359f71b2032246b1776593d0f9175db0245c07c007d5e4d
  | 9 => 0x245c07c
  | _ => 0
def PT_B : ℕ → ℕ
  | 5 => 0x1d72240003225007f22500bba42007a215005521003f820300fc225036f25100bc21201122230049225008e2310034224011e32000f2203002d214000c22402b122300452030316241007010003532130208241009321501a5215015525100d322402d6214000da3401d5204003f10001a521401122240072204010f103022e1010243231000d1000053225010520502b125200fe23502a225100f220402dc20402e82140128214015d20400a2204011010100bb104007b205049922100a021404aa204024b251024924103c02150075230011a203030110001ca24202c824100bb100001520302e821500bb10300f9205003f104000d101022220401da25100a520401c7241000d1030003224006d213012821503182150067210019a2420110102003f10303d52320049221017a25303522250222205000d1020341224002022502f820400db225004520500ce23100bb10200db2240138253036b2320062305035f212003f624010320400bb10102e621301012410260223007010200f4253007d23100fe23100ea25200e823100772310244203001e31200dd23100dc25300d825100d025300a0215028f224004e23102eb21303f3251009f252000d104024e23400d42130244204007d2530077253002022100672510290232006025103f42050110104005625202c2215004e25303f420300342520033253018d235002825101f2204012b21502302310012251000c252000724200db2230232221015f2050052213007b20401af235007010400c4221010021002362240212225032b215002022001ce23104812420019241013130504752510142225013f214002320302db101013522503ca22300a72230045204026e21401a6225016a10200ec2350033231007220500d8214012c23100d023400ce23500f920300bd224003621000a723503ca252034c2230110100010f1000000210
  | 6 => 0xa310032720400081040167101038321002a726301d220501ce20400e96430087a250086a15028e20600512360084a450014b01016121600abb05007aa35030420401f1603004a2250077a1500e9100028b2060076a4501e321600ea2050045214005a10100bf21501602040289623005b2160202210039434001a020600a421001db225008c23200ba21600c660400632020312214003f22500cc643025d206003c2240077a21003b225022421600bba100064a35003821501c3100032120501d7215004d101015631200c53500084221002123101e121500322150048102004710100cf3020084621018520401e464000a821601a0204010d21600bc64103993500309105017c350021d1050076102017b10100222150121712025fb510007a32022535001ed360021b203004da3501741020173102001d21400841000048a15006322100aa2140047a4500ab642020e1010014740001521600c32060008a31016710300a965201b92100018621020ea2500fb30101fc2040099a40021da30023f20600bd20502602610039a350277204001810000002240316205004f213020022303903060018102028520403062060099654028b205028d204015d2100129705000f103001e32000926130016216004020401e5105000921201e410500332100043232014a1020224215024d263000810300f71030007102015b216024b253003321502492510244252034100002c1221008462002e3205019335000f1216022536002c320500e9101010f3300018a450014a350129e420119214039110002db2050077642024a20500653600346350000ba2500962140066320000810001231000053216029f215003964001c0216015c220012910102322510050216021d621017b60201b92160092621034c65001c310502a4105017e21503ad204017461300bfb50014f22000c610303b930601c3a3401b7101005a641021e252016121500512140092a05024a204036536000a4216011f220000c212001221601a52260051203003c21600bf101003b216000772001ce20500bc103037c2050031216021026102772500007101020f2630103102015e22600486420032225020f2100270a210328a40013c301020425101a110500f022000ed31202012510200262030820600f710200f610202ed2500268a040007b0500c61000274e200175221028d20601fc20502a031601ac3500129712019620501e462100f022100bfb21034ca0400e1340019521501eb261018110001a110000d910400663300269206009910300481000181105022421000ec21601db2510365330019521402641050255206003d203018322500c43520181a34008710200f9206005b2150244340017310500c61020172105008410400c5360000f65301c362101a5224007a1030353205000b6430167105014aa210173a14020020400bf10300b52100008653019f225005b213000764200e22050183224017123101b7a0301c221000bc102007920601ac360034ca3101c625100bb1020167a0202d935001da22101a220500bc100016710001c1251007121600c030602be104006e22500641030000340010361302402030012215011921000bf615006021401bd214014b105014a101039d206030534001ed34002e22050329203014da240397360005c32000d03300099100023b604018b225014aa3400c9204013520601e3210007e61201ce2060396203005121502d531201a32610274e0302a4104018520501ec204000862502c0a2000d5204009f2210099102028b204004d10301fe204007520300481010123621013e22100471040096215031620400222260274e040109205019326200da206023c31601df205012910502981040119216028d2050087101019620600162150043215014b61300d9631028f20600932050123101007e10300391030156313008f2100188263039b1000349205007a10203bf3500123a24007610300bb610018225202af100038b206009320601473210093204028522303bb206004f20301b426002f3205028e20300d52050200206030535000613520175223007621001ed330006410201e4a21028f20500572020070210037225000bb61300cca0502be7400365350001810400462050014103006821001d434000f710500f6105016226301e121601ae205005a102013520301313210112320015c25201df204006d2260158261000b102016c2210061210010d21500f674102ba206026410400e9105006021003132050266204000921600c6a21025900000f3231004d102014f252015521401b7a04001621400e9a320047103010b204014ba2101d5105011921500d436001bc204016121401c3a21034334001ae20401a170501b9215013e2620096216011b22600ca36000d8216003910200cc10500d9231012961300f6a41009e3060136261024310502a4103007920500c6101029a33000be21600d324103c130600cca31011d204007e6240132253001a2040085215008662101a52250071215004f20500c6a4501b7105028d2150259a30033f2600122350007e61400d8215018f712019f22600bc10500c423100bb105014b1010274f200123252036921600776210076614011e253011d2510092100029220500181030264a2100141020099a2101ed35001a6105005f20501d2206000f102005a1000319210027722400f6b51010f2130056320000b10100a9101006461301be326000810200071030351100005a6210298102021200000a9a2400d035001002140266205001520300a4215005aa05006535001092020200205018f105030b206036610300fb25201296150353206009910100f5224020e10500f426300f32630092105020a104017e216023230600ee252025a2160142206025822502692030181102004862102552040092a3400c431200be214007661500312250087105026410100861050350101008410503bb20402902140075206008922601ea00000bfa40003d20500de26302fb205007a1050087a340086a2400d5203027010000f6a2100d92530084a010212a30034f20300d03400077105026810001ea103007610500be21000f121500d3264015b214018162100fa20401d22040124a520319216014b1000077a23008922502f3260023823102c6654006410500e5221000921000c121400aa21500c426302cf210006461003042060064a1401d51040076b310009215014d105023e21602c3204005a105005c22100c920603ad20600bb241013520500b5214014ba140222235035010002a7214020aa21007b202000862300b1252005aa13018520601bc205035c341023621600c232102431000000350015d205039520300a8206004d105015b215006b30300532310048105010b206004710500aa21000aa26300f9204036534000a92520063205004da14023ba15006d22001b72050331100007520400f22150213205035010200cc6210243a31024c21401b120600ec214012910000d973001a90000129104003910500b2301012720603a32050049350009b212009a203012310501a91030039a0101a61040308205014b6140091251007b20400d520601a220602fb2060296350020a10101ea73002ba20502fb20401e4a0300d12250123a2101df203008126300a021002032160060215037c2060022225025d2260018105031c206018f10400141050324102018b226007b203005121600f221400f0226039735001b23210018a21020aa3501962040001201006b26300f610401362060007105010a306010d214006925100222210067261006626300cca21022b206017400000493200007100020a100037b20600e910401cd2240008a34006225101202100060263034636001503500137202002e203014f35102c6101017010401d5103026620603222040071214005325300d910500d12240193330006920402ba20400c121600fd30600c5340039d20401b321500fc20600be21501b023600cc1040123a5200f22160045251005e21000ec215034f2060351a04006e210004020301a9730000f7100174a40038d206035a30601a72250343350037b20500a6250014d104034720500d821400e5302003c25201a0235003321402a2216003826100bc104026410000bb1040030261031620600e220400cc100027b226019322500d1226030c21000ff20301a610301933400160206019336001a020500ab10402d7103028f204018b235012423200a91050290210001f25201ca22400d4350006d22500de210001d251022f35000442310394350003122402b83510015231037521500ca350028621601231040121104000e214018f10301bc20600a9a21027a10100fa20500fb35103bf360009910500d9a53001221401fe2060046260009210100072420192205035110500002520112231007520500a421400852160069250017061401af21400bb71501030000289715015d215021c2140268101023b100008410202c122601b52060158215018f10001562160103104010b205002330200ed2100170101001a20502d93600077104023621500ee350006d22100f710400771000274f0100792030089224020e10000bba41024a206018fa31014a100014723103311010131a43007121300c436200d323203bf34000db20601be236017e21000dc23102a4a010274e21014d102000862400a9a5202922060167a150136215017f214005a104013523500d2206014b104014a1030044320013323602d7604023b1010039a21029e20501312310256306037220400f92050315b210040206016330600cc1010039100012c225027a1030394360031110200332160123224012121400bf000004810400e22060203215004710200533300292204014220500122100076715003d2060170712012362400bb00001216140322205014ba35000871000bf1040054223026810302d63300203214016f2060039104021d101005330600ab000006471500653400244350012a226012310201211010170b2501c421400a90000105216006820501037400031223031c205007661000ab103010d2100155216021d10000aa21600ff213001520600a9104008923100f7741007b206013620401b5205004710000f423500d9a4300f0213037b20400402050123a31002e2500121a3502c320601d13120188214002132003532040308204000f105023b103009210400de23500dc215000631001632260086000039d20501872100022224000c2030311215000810501342500007104007e00001e41010080350007a000008610400092140311615028720500841010008101014d100025822000bca21003e210007e1050070232028520600bba210274f130047a210115224007671401422040311a1301db2260077103031a25100f7a3500c4235019226002022140233306032720502af10501d721601ae20602552050064000021d10200c920500c320300e9a1500cc10300f12100305360029f216011320603212040064104010021500c610400d03600045320006021601c3101007aa4000c8226012236000d9100016f2050274f21014a65300e9a21005a103032220602cd20602852050195216031c204000772500bc10100a9224004d00000bb1010167640007031301272160042210000c20200a962400d9a31004d10401f110200c6a310283210000e2040045231013620500ab10201d4350007ea31033a21401fc20601e510301e4102003900000a910203bb20500bfa150007a42009121403ad20500bca350076a3102b533000bba3502882150039101010a22602d4350011b224027a10501d63500088216000872002c072001ec20601c021401fe20500c1215007e21503a0100009910402c610000fd216039734000fc2160064a210092103007e615027a10000a9a0101882150288214029f214021320601b4205034c100011d250032720601df206026810500b52150270a410018000005aa21007021301e4100026e71500140000181101006d2150086102006a2160312215000f0000086100007e101006921401c3102006821500672150304205001810101c421500bd2060092a21035830600003100014104006421400a91000099a310008000000f104017310300070000077102006121500da2160060235005f225007b2050064614
  | 7 => 0x1103000f1040023a40000e10100151000006a31000d1040000706001370600001000021e200013e540005a2500026060010e35003171600311010011e02000d721000c1030031a50001df500020b300005e3000096530004a160011e54000e603001a614001410300031030033e40002db400024b21002ab40001e2060008b30000fa51000a7060017a6000182050004a210009a500033a300029e200005f130011f1500041000031a400013102000a2060010e20001c621002ab600010f2400014000005f200029e300003a060002a04000aa0500121030033e300010e4000021040011101003010400096250006b41000b104000b6040011f50001ab3000101020001e2100006030021e050010f15000aa040015621000ea040021f200021f30000f103000e102002f104002e102000d10300086640005f40000a1010002a310001504000c340000210000156050028a030006b31002da50000c71000076540011e53000cb40000c102002d1050025e200011f540021e1000076160010f35002a1000010e41000db30000c610001e204000e2060011f140005405000fb51000220400011020001e410007b500006664000fb31000ca6000326060000104002ce20001a100002c103002b1050024b50002cf350001e250011501002c503000ea0300046540005e45002a105001050200196040004a060001a150009101001c20500114030006703000b1030000a360013613001ba50001c6050011f3200291040009b50002da400010f1000116020020b510010f03000a70400055020029504001a7050010f13001fb30001ca030004604000a103002210000036530029f2000106130001f020013b50000ea05001c262002c401000b705000f62400076060028104002db300021f40002330600147060008b60001df1000281000010f200011f340015a06000c613002ce3200026640025e030011e1000136160009b30000fb21000810300294020019a300014a50002c504002c7300011f3000071030025e05002db50001de40002cf300007b400011e13000140400091020008a610029e310029e410006b610010e2100271050031b40002bb500022101002eb60002b10400061030010f4500295050033f300001405002ce500005102001010500096160007a5100191000013b21000c6160026105000f106000e1060001642000cb300006a61001f100000410100226130031a30000065400042060005e25000f6100015706000f706000ea340025104000da5600291030029e510024b60001860500027050033e20000c1060025f4500006060025504000772100247210024102000c750000ca14001e2050020a41001f1020018a03000db60001e6060008102001e605001ca04001ea030001501002910000071020004a05000cb210023104001e101002fb50001a706000a6060007100001f6240024b400029a310009623000ca5000061020025402000b106001a7040005101000210300077030005f350020b400028a36000b706000ba150013251000aa030007b2100041030025f200031b20000a1060025e130025e430005f500027104001ca210033f100009721000aa45000a2050005f250032a30001df20000cb60001a1020010241000a6050023b0100191020018206000cb20000f2520019a05000e60600261040001e040005f14000a2040023a010012706000310200282060027a36002210500011010008624000c251001a624002cf200012606000010300126050021103002550000055010021e30001f7040006b200021f35002410500215030025e1500091060001e150010e0500021020010e03002ab300009a34000540300201050020a500017b40000ca200025a35001960500066030005f32001a7160015a050000a50002310300042050020a51001f7160025f04001f1010015a03001ba60001de300023a500007a4000177100001f04002ce400011e0400241000020b600025f21000fa500023b2000214010023a160017a300005e50001e1050023706002fb600017610000d100001de100010500000e2040018a040005f3400011000006a210001f25000e6040023a310023a4100001020006b60001d10300071060008a45001c105001c206001df35001d5030017b5000282050012604001f6040021504002db60002cf500007a410015a04001ea0600131000029f300005e1300137030001f15002eb30002cf1000317060001e420012102000610100186040022104001f6140000b50001b10500051050033f050023b06001a105001e1000009b210006a4500211020023a51001de500000b2000191010005a34000e2030004106002540500181010005e340005f12000d10200046060021e250004a4200201040022a3600015000004a0400055030023216002ce100017104002bb3000246650001402001f105000f704001de21001de3100031060002a210001f210020b500020100001610400206100018a05000e20500151040003a34001ea04001d50400236530028a0600027060029e40001fa32001e104000762300107150013a510021f120011f040020a42001fa46000f7260025f050002101000fb300014650002da60000b102002b100001d102001de410011e300021b05001ea210017b600002a45000c7160010a410025f03001ea360000b400029f500011e5000026030008100000fa520006a20001de250009b40000a1020014101001c1000006b400006b01001b104001da150021404000ca51001ba30001ca410001e020018606001ca0500191050006a0100047060001f45000a6210013104000a20300286060002a030018104002bb600014100000110500214050012106001aa320000106001ba210010f400011104000c3500001a23001aa46002164200177130006b5100115040019a460000a4000171030001f01003260400042040001e45000ba0500046050023a30000f7160004a0300047040005e120018a36001e604000f101000e1040021e35000d1060002604001460600206640028a050001502000ba210009100000c7130007603000c1040017a2600152060005f10001922100022030021400000da40001a625000da600007a5000196210008a600002703001d404002ab50000a6030016a360014a30001b10000114010015a16000f7210029f4000295000008b40001ab32002eb40001c60600104020025e040028605001d4050001f42000c7140011e320011e420015a210010a210005e1500186030031a200023606000fa32001c203000e100001d642000b1050010e13000f6140023b300023b40001c6620005e14001ea0500115050033e100001f410002621000770600137210008a41001de35000ca2100105040022706000a1050014a460014b300023a20002270400121050005505001e621001b664001a62000111030011e520021e140002a060019625000db40001d5010017b20000c74000027040024b300032100002c740000c2140010e43001c6040013a36000ea06000410500186540006a41000ca40000c614000e103000d105002bb4000042030012a410010e15000f6060020102000e6050017a500004705000c1010011f02000f604001c6030001e0100176530031b30001e6030010a35000aa06000da320009104002fb300031606000fa460033f20000ea16000a100000da410003105001f104001820300166500033e0500187050015652002db2000022060018100000ca360011f1300126260002a050021e400025613001e1030010f210028204001010000146040021f1000066050029e500028604000210600176150023b500021f05000f100000b1010012a3000046030005e20001fb50001d101001c104001c20400286030001e0500137040014652000a10400081050000a200011405001de15000ba460013a50002d7100007101000cb5000104040002205001b102001df300018a060019606001a104000bb30001e2030009a300008a5100136510002605002d6100019104001de430001505000aa1600126250001104001520500181030019205000610500097060010405002ce30000b606001165300001050005e100022703000510400007030005f4500152030010641001771500055040006a5100171020004102000f65200091030019a21000e653001de200010f05000d6250017b30000a604001ba40000f6160008a30002510000227050016103000c651001c1030005f300015606001f7060011502001510100282030020a4000014010008b5000076130009a16000aa210010503001df40001ca060003104002eb50001b1030005a300005401000ba30001a103000b1000015204000b20500067050009a310009a4100191030015604000b6050001f05001a60400156030017714002f1000005e320005e4200182040006a400008104002da30001b62100141040002105000b621000462100326050012100002fb40000da500031b5000071040006a6000054000008a4000171010005e400017a400033f40002cf40000a6240009a51000470300131030008a31001610200061040011e15000a7030012104001425000317100015103000db500005103002b1020028a040007a36000660100111020010e240017a20000fb50000031000316100004104000921600101030005e35002e100000db210000000002da200011f10000ca30
  | 8 => 0x1030000f35000050300004000000e210000e31000050400001020000e410000e250000a150000f020000404000040500006420000e3500005010000e0400001010000e150000e430000f0400001000000f250000f150000e420000f430000f03000050000004020000f210000f230000e020000f4500001050000a230000e230000f010000e4500005020000f420000f410000e010000e050000e03000050500001040000f3100004010000f0500000000000403
  | _ => 0
def Z_B (s : ℕ) := bar 81 (Sgen 81 9 xs_B PT_B) NN_B (idxGen NN_B HT_B) id pool_B s
theorem z_B_0 : span (Z_B 0) 0 0 = true := rfl
theorem z_B_1 : span (Z_B 1) 0 0 = true := rfl
theorem z_B_2 : span (Z_B 2) 0 0 = true := rfl
theorem z_B_3 : span (Z_B 3) 0 0 = true := rfl
theorem z_B_4 : span (Z_B 4) 0 0 = true := rfl
theorem h_B_5_0 : span (Z_B 5) 12 0 = true := by decide +kernel
theorem h_B_5_12 : span (Z_B 5) 12 12 = true := by decide +kernel
theorem h_B_5_24 : span (Z_B 5) 12 24 = true := by decide +kernel
theorem h_B_5_36 : span (Z_B 5) 12 36 = true := by decide +kernel
theorem h_B_5_48 : span (Z_B 5) 12 48 = true := by decide +kernel
theorem h_B_5_60 : span (Z_B 5) 12 60 = true := by decide +kernel
theorem h_B_5_72 : span (Z_B 5) 12 72 = true := by decide +kernel
theorem h_B_5_84 : span (Z_B 5) 12 84 = true := by decide +kernel
theorem h_B_5_96 : span (Z_B 5) 12 96 = true := by decide +kernel
theorem h_B_5_108 : span (Z_B 5) 12 108 = true := by decide +kernel
theorem h_B_5_120 : span (Z_B 5) 12 120 = true := by decide +kernel
theorem h_B_5_132 : span (Z_B 5) 12 132 = true := by decide +kernel
theorem h_B_5_144 : span (Z_B 5) 12 144 = true := by decide +kernel
theorem h_B_5_156 : span (Z_B 5) 12 156 = true := by decide +kernel
theorem h_B_5_168 : span (Z_B 5) 12 168 = true := by decide +kernel
theorem h_B_5_180 : span (Z_B 5) 12 180 = true := by decide +kernel
theorem h_B_5_192 : span (Z_B 5) 6 192 = true := by decide +kernel
theorem z_B_5 : span (Z_B 5) 198 0 = true := (@span_join (Z_B 5) 12 0 186 h_B_5_0 (@span_join (Z_B 5) 12 12 174 h_B_5_12 (@span_join (Z_B 5) 12 24 162 h_B_5_24 (@span_join (Z_B 5) 12 36 150 h_B_5_36 (@span_join (Z_B 5) 12 48 138 h_B_5_48 (@span_join (Z_B 5) 12 60 126 h_B_5_60 (@span_join (Z_B 5) 12 72 114 h_B_5_72 (@span_join (Z_B 5) 12 84 102 h_B_5_84 (@span_join (Z_B 5) 12 96 90 h_B_5_96 (@span_join (Z_B 5) 12 108 78 h_B_5_108 (@span_join (Z_B 5) 12 120 66 h_B_5_120 (@span_join (Z_B 5) 12 132 54 h_B_5_132 (@span_join (Z_B 5) 12 144 42 h_B_5_144 (@span_join (Z_B 5) 12 156 30 h_B_5_156 (@span_join (Z_B 5) 12 168 18 h_B_5_168 (@span_join (Z_B 5) 12 180 6 h_B_5_180 h_B_5_192))))))))))))))))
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
theorem h_B_6_1092 : span (Z_B 6) 12 1092 = true := by decide +kernel
theorem h_B_6_1104 : span (Z_B 6) 12 1104 = true := by decide +kernel
theorem h_B_6_1116 : span (Z_B 6) 12 1116 = true := by decide +kernel
theorem h_B_6_1128 : span (Z_B 6) 12 1128 = true := by decide +kernel
theorem h_B_6_1140 : span (Z_B 6) 12 1140 = true := by decide +kernel
theorem h_B_6_1152 : span (Z_B 6) 12 1152 = true := by decide +kernel
theorem h_B_6_1164 : span (Z_B 6) 12 1164 = true := by decide +kernel
theorem h_B_6_1176 : span (Z_B 6) 12 1176 = true := by decide +kernel
theorem h_B_6_1188 : span (Z_B 6) 12 1188 = true := by decide +kernel
theorem h_B_6_1200 : span (Z_B 6) 12 1200 = true := by decide +kernel
theorem h_B_6_1212 : span (Z_B 6) 12 1212 = true := by decide +kernel
theorem h_B_6_1224 : span (Z_B 6) 12 1224 = true := by decide +kernel
theorem h_B_6_1236 : span (Z_B 6) 12 1236 = true := by decide +kernel
theorem h_B_6_1248 : span (Z_B 6) 12 1248 = true := by decide +kernel
theorem h_B_6_1260 : span (Z_B 6) 8 1260 = true := by decide +kernel
theorem z_B_6 : span (Z_B 6) 1268 0 = true := (@span_join (Z_B 6) 12 0 1256 h_B_6_0 (@span_join (Z_B 6) 12 12 1244 h_B_6_12 (@span_join (Z_B 6) 12 24 1232 h_B_6_24 (@span_join (Z_B 6) 12 36 1220 h_B_6_36 (@span_join (Z_B 6) 12 48 1208 h_B_6_48 (@span_join (Z_B 6) 12 60 1196 h_B_6_60 (@span_join (Z_B 6) 12 72 1184 h_B_6_72 (@span_join (Z_B 6) 12 84 1172 h_B_6_84 (@span_join (Z_B 6) 12 96 1160 h_B_6_96 (@span_join (Z_B 6) 12 108 1148 h_B_6_108 (@span_join (Z_B 6) 12 120 1136 h_B_6_120 (@span_join (Z_B 6) 12 132 1124 h_B_6_132 (@span_join (Z_B 6) 12 144 1112 h_B_6_144 (@span_join (Z_B 6) 12 156 1100 h_B_6_156 (@span_join (Z_B 6) 12 168 1088 h_B_6_168 (@span_join (Z_B 6) 12 180 1076 h_B_6_180 (@span_join (Z_B 6) 12 192 1064 h_B_6_192 (@span_join (Z_B 6) 12 204 1052 h_B_6_204 (@span_join (Z_B 6) 12 216 1040 h_B_6_216 (@span_join (Z_B 6) 12 228 1028 h_B_6_228 (@span_join (Z_B 6) 12 240 1016 h_B_6_240 (@span_join (Z_B 6) 12 252 1004 h_B_6_252 (@span_join (Z_B 6) 12 264 992 h_B_6_264 (@span_join (Z_B 6) 12 276 980 h_B_6_276 (@span_join (Z_B 6) 12 288 968 h_B_6_288 (@span_join (Z_B 6) 12 300 956 h_B_6_300 (@span_join (Z_B 6) 12 312 944 h_B_6_312 (@span_join (Z_B 6) 12 324 932 h_B_6_324 (@span_join (Z_B 6) 12 336 920 h_B_6_336 (@span_join (Z_B 6) 12 348 908 h_B_6_348 (@span_join (Z_B 6) 12 360 896 h_B_6_360 (@span_join (Z_B 6) 12 372 884 h_B_6_372 (@span_join (Z_B 6) 12 384 872 h_B_6_384 (@span_join (Z_B 6) 12 396 860 h_B_6_396 (@span_join (Z_B 6) 12 408 848 h_B_6_408 (@span_join (Z_B 6) 12 420 836 h_B_6_420 (@span_join (Z_B 6) 12 432 824 h_B_6_432 (@span_join (Z_B 6) 12 444 812 h_B_6_444 (@span_join (Z_B 6) 12 456 800 h_B_6_456 (@span_join (Z_B 6) 12 468 788 h_B_6_468 (@span_join (Z_B 6) 12 480 776 h_B_6_480 (@span_join (Z_B 6) 12 492 764 h_B_6_492 (@span_join (Z_B 6) 12 504 752 h_B_6_504 (@span_join (Z_B 6) 12 516 740 h_B_6_516 (@span_join (Z_B 6) 12 528 728 h_B_6_528 (@span_join (Z_B 6) 12 540 716 h_B_6_540 (@span_join (Z_B 6) 12 552 704 h_B_6_552 (@span_join (Z_B 6) 12 564 692 h_B_6_564 (@span_join (Z_B 6) 12 576 680 h_B_6_576 (@span_join (Z_B 6) 12 588 668 h_B_6_588 (@span_join (Z_B 6) 12 600 656 h_B_6_600 (@span_join (Z_B 6) 12 612 644 h_B_6_612 (@span_join (Z_B 6) 12 624 632 h_B_6_624 (@span_join (Z_B 6) 12 636 620 h_B_6_636 (@span_join (Z_B 6) 12 648 608 h_B_6_648 (@span_join (Z_B 6) 12 660 596 h_B_6_660 (@span_join (Z_B 6) 12 672 584 h_B_6_672 (@span_join (Z_B 6) 12 684 572 h_B_6_684 (@span_join (Z_B 6) 12 696 560 h_B_6_696 (@span_join (Z_B 6) 12 708 548 h_B_6_708 (@span_join (Z_B 6) 12 720 536 h_B_6_720 (@span_join (Z_B 6) 12 732 524 h_B_6_732 (@span_join (Z_B 6) 12 744 512 h_B_6_744 (@span_join (Z_B 6) 12 756 500 h_B_6_756 (@span_join (Z_B 6) 12 768 488 h_B_6_768 (@span_join (Z_B 6) 12 780 476 h_B_6_780 (@span_join (Z_B 6) 12 792 464 h_B_6_792 (@span_join (Z_B 6) 12 804 452 h_B_6_804 (@span_join (Z_B 6) 12 816 440 h_B_6_816 (@span_join (Z_B 6) 12 828 428 h_B_6_828 (@span_join (Z_B 6) 12 840 416 h_B_6_840 (@span_join (Z_B 6) 12 852 404 h_B_6_852 (@span_join (Z_B 6) 12 864 392 h_B_6_864 (@span_join (Z_B 6) 12 876 380 h_B_6_876 (@span_join (Z_B 6) 12 888 368 h_B_6_888 (@span_join (Z_B 6) 12 900 356 h_B_6_900 (@span_join (Z_B 6) 12 912 344 h_B_6_912 (@span_join (Z_B 6) 12 924 332 h_B_6_924 (@span_join (Z_B 6) 12 936 320 h_B_6_936 (@span_join (Z_B 6) 12 948 308 h_B_6_948 (@span_join (Z_B 6) 12 960 296 h_B_6_960 (@span_join (Z_B 6) 12 972 284 h_B_6_972 (@span_join (Z_B 6) 12 984 272 h_B_6_984 (@span_join (Z_B 6) 12 996 260 h_B_6_996 (@span_join (Z_B 6) 12 1008 248 h_B_6_1008 (@span_join (Z_B 6) 12 1020 236 h_B_6_1020 (@span_join (Z_B 6) 12 1032 224 h_B_6_1032 (@span_join (Z_B 6) 12 1044 212 h_B_6_1044 (@span_join (Z_B 6) 12 1056 200 h_B_6_1056 (@span_join (Z_B 6) 12 1068 188 h_B_6_1068 (@span_join (Z_B 6) 12 1080 176 h_B_6_1080 (@span_join (Z_B 6) 12 1092 164 h_B_6_1092 (@span_join (Z_B 6) 12 1104 152 h_B_6_1104 (@span_join (Z_B 6) 12 1116 140 h_B_6_1116 (@span_join (Z_B 6) 12 1128 128 h_B_6_1128 (@span_join (Z_B 6) 12 1140 116 h_B_6_1140 (@span_join (Z_B 6) 12 1152 104 h_B_6_1152 (@span_join (Z_B 6) 12 1164 92 h_B_6_1164 (@span_join (Z_B 6) 12 1176 80 h_B_6_1176 (@span_join (Z_B 6) 12 1188 68 h_B_6_1188 (@span_join (Z_B 6) 12 1200 56 h_B_6_1200 (@span_join (Z_B 6) 12 1212 44 h_B_6_1212 (@span_join (Z_B 6) 12 1224 32 h_B_6_1224 (@span_join (Z_B 6) 12 1236 20 h_B_6_1236 (@span_join (Z_B 6) 12 1248 8 h_B_6_1248 h_B_6_1260)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
theorem h_B_7_960 : span (Z_B 7) 4 960 = true := by decide +kernel
theorem z_B_7 : span (Z_B 7) 964 0 = true := (@span_join (Z_B 7) 12 0 952 h_B_7_0 (@span_join (Z_B 7) 12 12 940 h_B_7_12 (@span_join (Z_B 7) 12 24 928 h_B_7_24 (@span_join (Z_B 7) 12 36 916 h_B_7_36 (@span_join (Z_B 7) 12 48 904 h_B_7_48 (@span_join (Z_B 7) 12 60 892 h_B_7_60 (@span_join (Z_B 7) 12 72 880 h_B_7_72 (@span_join (Z_B 7) 12 84 868 h_B_7_84 (@span_join (Z_B 7) 12 96 856 h_B_7_96 (@span_join (Z_B 7) 12 108 844 h_B_7_108 (@span_join (Z_B 7) 12 120 832 h_B_7_120 (@span_join (Z_B 7) 12 132 820 h_B_7_132 (@span_join (Z_B 7) 12 144 808 h_B_7_144 (@span_join (Z_B 7) 12 156 796 h_B_7_156 (@span_join (Z_B 7) 12 168 784 h_B_7_168 (@span_join (Z_B 7) 12 180 772 h_B_7_180 (@span_join (Z_B 7) 12 192 760 h_B_7_192 (@span_join (Z_B 7) 12 204 748 h_B_7_204 (@span_join (Z_B 7) 12 216 736 h_B_7_216 (@span_join (Z_B 7) 12 228 724 h_B_7_228 (@span_join (Z_B 7) 12 240 712 h_B_7_240 (@span_join (Z_B 7) 12 252 700 h_B_7_252 (@span_join (Z_B 7) 12 264 688 h_B_7_264 (@span_join (Z_B 7) 12 276 676 h_B_7_276 (@span_join (Z_B 7) 12 288 664 h_B_7_288 (@span_join (Z_B 7) 12 300 652 h_B_7_300 (@span_join (Z_B 7) 12 312 640 h_B_7_312 (@span_join (Z_B 7) 12 324 628 h_B_7_324 (@span_join (Z_B 7) 12 336 616 h_B_7_336 (@span_join (Z_B 7) 12 348 604 h_B_7_348 (@span_join (Z_B 7) 12 360 592 h_B_7_360 (@span_join (Z_B 7) 12 372 580 h_B_7_372 (@span_join (Z_B 7) 12 384 568 h_B_7_384 (@span_join (Z_B 7) 12 396 556 h_B_7_396 (@span_join (Z_B 7) 12 408 544 h_B_7_408 (@span_join (Z_B 7) 12 420 532 h_B_7_420 (@span_join (Z_B 7) 12 432 520 h_B_7_432 (@span_join (Z_B 7) 12 444 508 h_B_7_444 (@span_join (Z_B 7) 12 456 496 h_B_7_456 (@span_join (Z_B 7) 12 468 484 h_B_7_468 (@span_join (Z_B 7) 12 480 472 h_B_7_480 (@span_join (Z_B 7) 12 492 460 h_B_7_492 (@span_join (Z_B 7) 12 504 448 h_B_7_504 (@span_join (Z_B 7) 12 516 436 h_B_7_516 (@span_join (Z_B 7) 12 528 424 h_B_7_528 (@span_join (Z_B 7) 12 540 412 h_B_7_540 (@span_join (Z_B 7) 12 552 400 h_B_7_552 (@span_join (Z_B 7) 12 564 388 h_B_7_564 (@span_join (Z_B 7) 12 576 376 h_B_7_576 (@span_join (Z_B 7) 12 588 364 h_B_7_588 (@span_join (Z_B 7) 12 600 352 h_B_7_600 (@span_join (Z_B 7) 12 612 340 h_B_7_612 (@span_join (Z_B 7) 12 624 328 h_B_7_624 (@span_join (Z_B 7) 12 636 316 h_B_7_636 (@span_join (Z_B 7) 12 648 304 h_B_7_648 (@span_join (Z_B 7) 12 660 292 h_B_7_660 (@span_join (Z_B 7) 12 672 280 h_B_7_672 (@span_join (Z_B 7) 12 684 268 h_B_7_684 (@span_join (Z_B 7) 12 696 256 h_B_7_696 (@span_join (Z_B 7) 12 708 244 h_B_7_708 (@span_join (Z_B 7) 12 720 232 h_B_7_720 (@span_join (Z_B 7) 12 732 220 h_B_7_732 (@span_join (Z_B 7) 12 744 208 h_B_7_744 (@span_join (Z_B 7) 12 756 196 h_B_7_756 (@span_join (Z_B 7) 12 768 184 h_B_7_768 (@span_join (Z_B 7) 12 780 172 h_B_7_780 (@span_join (Z_B 7) 12 792 160 h_B_7_792 (@span_join (Z_B 7) 12 804 148 h_B_7_804 (@span_join (Z_B 7) 12 816 136 h_B_7_816 (@span_join (Z_B 7) 12 828 124 h_B_7_828 (@span_join (Z_B 7) 12 840 112 h_B_7_840 (@span_join (Z_B 7) 12 852 100 h_B_7_852 (@span_join (Z_B 7) 12 864 88 h_B_7_864 (@span_join (Z_B 7) 12 876 76 h_B_7_876 (@span_join (Z_B 7) 12 888 64 h_B_7_888 (@span_join (Z_B 7) 12 900 52 h_B_7_900 (@span_join (Z_B 7) 12 912 40 h_B_7_912 (@span_join (Z_B 7) 12 924 28 h_B_7_924 (@span_join (Z_B 7) 12 936 16 h_B_7_936 (@span_join (Z_B 7) 12 948 4 h_B_7_948 h_B_7_960))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem h_B_8_0 : span (Z_B 8) 12 0 = true := by decide +kernel
theorem h_B_8_12 : span (Z_B 8) 12 12 = true := by decide +kernel
theorem h_B_8_24 : span (Z_B 8) 12 24 = true := by decide +kernel
theorem h_B_8_36 : span (Z_B 8) 12 36 = true := by decide +kernel
theorem h_B_8_48 : span (Z_B 8) 4 48 = true := by decide +kernel
theorem z_B_8 : span (Z_B 8) 52 0 = true := (@span_join (Z_B 8) 12 0 40 h_B_8_0 (@span_join (Z_B 8) 12 12 28 h_B_8_12 (@span_join (Z_B 8) 12 24 16 h_B_8_24 (@span_join (Z_B 8) 12 36 4 h_B_8_36 h_B_8_48))))
theorem h_B_9_0 : span (Z_B 9) 1 0 = true := by decide +kernel
theorem z_B_9 : span (Z_B 9) 1 0 = true := h_B_9_0
theorem base_B : ∀ s : ℕ, HasCircuitSize 6 f_B s → 10 ≤ s := by
  refine prove_base 6 81 9 f_B rows_B xs_B pool_B NN_B HT_B PT_B
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (15 : ℕ).testBit i.val, by decide +kernel⟩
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

lemma lo_0 (t : Nat) (h : HasCircuitSize 6 (tableFn 16755792534021636096) t) : 10 ≤ t := by
  let r : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  have eq : (fun x : Fin 6 → Bool => tableFn 16755792534021636096 (x ∘ r)) = (fun x : Fin 6 → Bool => (16755792534021636096 : ℕ).testBit (tableIndex x)) := by decide +kernel
  have mapped := yn r (tableFn 16755792534021636096) t h
  rw [eq] at mapped
  exact Leaf927.base_B t mapped

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [13, 14]⟩], 15⟩

lemma upper : HasCircuitSize 6 (tableFn 16755792534021636096) 10 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = (tableFn 16755792534021636096) :=
    equalSix (by decide)
  exact congrFun eq

end PEqualNP.Outside.V_meta_77155__k10

theorem PEqualNP.Outside.V_meta_77155__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755792534021636096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755792534021636096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77155__k10.upper, PEqualNP.Outside.V_meta_77155__k10.lo_0⟩
