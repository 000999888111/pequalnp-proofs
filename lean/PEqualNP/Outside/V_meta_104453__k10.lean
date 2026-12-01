import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104453__k10

theorem credit_adapted_from_V_meta_75411__k9_L_meta_9129_L_meta_9349_V_meta_9507__k4_V_meta_9788__k6_V_meta_9830__k5__by_1bladesilver_k_sandhu_ilovelisasu_Nico_Habets_Stasana_foudres : True := trivial

section elim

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
lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bool)
   (hand:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
   (hc:Sum.inl b ∈ ins):∃ c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 . have:=hand rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ko]
 . have:=hor rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma vs (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c) :
   (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [hnone];simp
def wl (g:Gate):Bool :=
 match g.op with
 | GateOp.or => true
 | _ => false
lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)) :
   ∃ c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]
lemma q54 {n : ℕ} (gs:List Gate):∀ L:List (Finset (Fin n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil => intro L;rfl
 | cons g gs ih =>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,List.length_nil]
   omega
lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
   ∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j : ℕ,¬ D j->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,¬ D j->Fin.last n ∉ (zb gs L).getD j ∅:=by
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
     exact h a (hno g List.mem_cons_self a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n : ℕ) (gs:List Gate) (hnok:∀ g ∈ gs,NOk g) (o : ℕ)
   (hdep:Fin.last n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c) :
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
   intro e
   apply hout false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o hon hdep
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h => hnok g' (List.mem_append_left _ h)
 have hpostn:∀ g' ∈ post,NOk g' :=
   fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g) :=
   fun b => by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length :=
   fun b => q29 n pre (qd n b,[])
 have hB2:=fun b => vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
     = Sum.inl b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b => q29 n post (qa n (elim n pre (qd n b,[])) g)
 have hlen:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length :=
     zt n n pre (qd n false,[]) hpren (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) hpostn
     (by rw [hBl];omega) ⟨false,hBn false⟩ h2
   have:=hA2 false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
   (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) hpostn
     (by rw [hBl];omega) ⟨c,hc⟩ h3
   have:=hA2 (wl g)
   have:=hB2 (wl g)
   rw [hsplit,hlen]
   omega
 . exfalso
   have hom:o≠n+1+pre.length:=by
     intro e
     apply hout (wl g) c
     rw [hsplit,e,wy n _ _ post _ (by rw [hBl];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at hdep
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j => j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e => hj (Or.inl e)
       . exact fun e => hj (Or.inr e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1
lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∀ b:Bool,∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bool) (y:Fin n->Bool),
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bool) (y:Fin n->Bool),
     ze (q3 (elim n gs (qd n b,[])).2 (List.ofFn y))
       ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
   intro b y
   rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
   intro b c hst
   obtain ⟨y,y',hne⟩:=hnc b
   apply hne
   rw [← hval b y,← hval b y',hst];rfl
 have hsupp:Fin.last n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra hns
   obtain ⟨x,hx⟩:=hdep
   apply hx
   have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Fin.last n:=fun e => hns (e ▸ hk)
       simp [fUN this])
   rw [← hevg,← hevg]
   exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c => exact absurd hst (hout b c)
 | inr j =>
   refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
     ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval b y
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
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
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
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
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

end elim

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def tb (T : ℕ) (x : Fin 7 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def pt (r : ℕ) : Fin 7 → Bool := fun i => r.testBit i
def sb (r p : ℕ) (b : Bool) : ℕ := bif b then r ||| 2 ^ p else (r ||| 2 ^ p) - 2 ^ p
theorem ti_pt : ∀ r < 128, PEqualNP.MetaComplexity.tableIndex (pt r) = r := by decide +kernel
theorem pt_ti : ∀ x : Fin 7 → Bool, pt (PEqualNP.MetaComplexity.tableIndex x) = x := by decide +kernel
theorem ti_lt : ∀ x : Fin 7 → Bool, PEqualNP.MetaComplexity.tableIndex x < 128 := by decide +kernel
theorem up_pt : ∀ r < 128, ∀ p : Fin 7, ∀ b : Bool, Function.update (pt r) p b = pt (sb r p b) := by decide +kernel
theorem sb_lt : ∀ r < 128, ∀ p : Fin 7, ∀ b : Bool, sb r p b < 128 := by decide +kernel
def res (T T' : ℕ) (p : ℕ) (b : Bool) : Bool :=
  (List.range 128).all fun r => T'.testBit r == T.testBit (sb r p b)
def dep (T p d : ℕ) : Bool := decide (d < 128) && (T.testBit (sb d p (!d.testBit p)) != T.testBit d)
def vry (T u v : ℕ) : Bool := decide (u < 128) && decide (v < 128) && (T.testBit u != T.testBit v)

theorem res_eq {T T' : ℕ} {p : Fin 7} {b : Bool} (h : res T T' p b = true) :
    (fun x => tb T (Function.update x p b)) = tb T' := by
  funext x
  obtain ⟨r, hr, rfl⟩ : ∃ r, r < 128 ∧ x = pt r := ⟨_, ti_lt x, (pt_ti x).symm⟩
  have h1 := List.all_eq_true.1 h r (List.mem_range.2 hr)
  have h2 : T'.testBit r = T.testBit (sb r p b) := by simpa using h1
  unfold tb
  rw [up_pt r hr, ti_pt _ (sb_lt r hr p b), ti_pt r hr, h2]

theorem dep_ex {T d : ℕ} {p : Fin 7} (h : dep T p d = true) :
    ∃ x : Fin 7 → Bool, tb T (Function.update x p (!x p)) ≠ tb T x := by
  unfold dep at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hne⟩ := h
  refine ⟨pt d, ?_⟩
  have e : (pt d) p = d.testBit p := rfl
  unfold tb
  rw [e, up_pt d hd, ti_pt _ (sb_lt d hd p _), ti_pt d hd]
  simpa using hne

theorem vry_ex {T T' u v : ℕ} {p : Fin 7} {b : Bool} (h : res T T' p b = true) (hv : vry T' u v = true) :
    ∃ x y : Fin 7 → Bool, tb T (Function.update x p b) ≠ tb T (Function.update y p b) := by
  unfold vry at hv
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨hu, hw⟩, hne⟩ := hv
  refine ⟨pt u, pt v, ?_⟩
  have e1 : tb T (Function.update (pt u) p b) = tb T' (pt u) := congrFun (res_eq h) (pt u)
  have e2 : tb T (Function.update (pt v) p b) = tb T' (pt v) := congrFun (res_eq h) (pt v)
  rw [e1, e2]
  unfold tb
  rw [ti_pt u hu, ti_pt v hw]
  simpa using hne

theorem e1 {T T' k : ℕ} (p : Fin 7) (b : Bool) (d u v : ℕ) (h : res T T' p b = true) (hd : dep T p d = true)
    (hv : vry T' u v = true) (L : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T') t → k ≤ t) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → k + 1 ≤ t := by
  intro t ht
  obtain ⟨s', h1, h2⟩ := q70 6 (tb T) p b t (dep_ex hd) (vry_ex h hv) ht
  have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T') s' := by
    rw [← res_eq h]; exact h2
  have := L s' h3
  omega

theorem e2 {T T0 T1 k : ℕ} (p : Fin 7) (d u v u' v' : ℕ) (h0 : res T T0 p false = true)
    (h1 : res T T1 p true = true) (hd : dep T p d = true) (hv : vry T0 u v = true) (hv' : vry T1 u' v' = true)
    (L0 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T0) t → k ≤ t)
    (L1 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T1) t → k ≤ t) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → k + 2 ≤ t := by
  intro t ht
  obtain ⟨b, s', hs, hc⟩ := q141 6 (tb T) p t (dep_ex hd)
    (fun b => by cases b; exacts [vry_ex h0 hv, vry_ex h1 hv']) ht
  cases b
  · have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T0) s' := by
      rw [← res_eq h0]; exact hc
    have := L0 s' h3
    omega
  · have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T1) s' := by
      rw [← res_eq h1]; exact hc
    have := L1 s' h3
    omega

theorem lf (T s : ℕ) (rows : List ℕ) (hr : rows.all (fun r => decide (r < 128)) = true)
    (hU : ¬ FormulaSat (enc2 7 s (fun r => T.testBit r) rows)) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → s + 1 ≤ t := by
  intro t h
  by_contra hlt
  obtain ⟨D, hD, hs, he⟩ := h
  have hR : ∀ r ∈ rows, r < 128 := fun r hm => of_decide_eq_true (List.all_eq_true.1 hr r hm)
  have hv := valid_ofCirc 7 s (fun r => T.testBit r) (· ∈ rows) D hD
    (by have h0 : D.gates.length ≤ t := hs; omega) (fun r hm => by
      refine (he (pt r)).trans ?_
      show T.testBit (PEqualNP.MetaComplexity.tableIndex (pt r)) = T.testBit r
      rw [ti_pt r (hR r hm)])
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact hU ⟨val 7 s M, enc2_sat hR hM hnf hlx⟩

theorem w5 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340277174703306882224190799899808235520) t → 1 ≤ t :=
  e1 (T' := 340282366920938463444927863358058659840) (k := 0) 4 true 64 0 64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ => Nat.zero_le _)

theorem w6 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920938463463374325961086402560) t → 1 ≤ t :=
  e1 (T' := 340282366920938463444927863358058659840) (k := 0) 4 false 0 0 64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ => Nat.zero_le _)

theorem w4 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282346717757017621976724692365475840) t → 3 ≤ t :=
  e2 (T0 := 340277174703306882224190799899808235520) (T1 := 340282366920938463463374325961086402560) (k := 1) 3 16 0 80 0 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w5 w6

theorem w3 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282346717757017622048781186891776000) t → 4 ≤ t :=
  e1 (T' := 340282346717757017621976724692365475840) (k := 3) 5 false 8 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) w4

theorem w7 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920938458759454868635815772160) t → 4 ≤ t :=
  e1 (T' := 340282346717757017621976724692365475840) (k := 3) 5 false 0 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) w4

theorem w2 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282365732516021045489804668232007680) t → 6 ≤ t :=
  e2 (T0 := 340282346717757017622048781186891776000) (T1 := 340282366920938458759454868635815772160) (k := 4) 2 32 0 24 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w3 w7

def w10_r : List ℕ := [0, 8, 16, 24, 32, 40, 48]

def w10_f : List (List ℕ) := enc2 7 3 (fun r => (340282346717447537334593918987812208640 : ℕ).testBit r) w10_r

def w10_k : List Nat := [
0x56458c00304005896158000000003ed5f3e95e3e4f83dc00000c0260bf18d5d25cf63d4003d0f35709618895250000015b3c95a3c4be3c000564ef3b95855d565540000000001542f4ed3b0000000054d525455053c0000000538933acea3a40053400530e8248e7398bc06c0d00c0a0240100806,
0x40000000000c75e8c6039795e000001775d901000005d4145d000000c50000000000000000001340000000000c80000000000005cc1d2783d5c8ff0bc3c0ec3a000fe0005a0e4383f44e1344c00000000c430cc25c49d2709b000005c16f2696e5b56c5ad6a00000001693f0995a1675996500000,
0x40063d8e634000c45013c1c088330f80032c002818c4410f62c00438654350c6298962000328c961c0042d86000000010a190000000000000000000007600000000006158427c0060d8200000424753201717981601081745c16c0041d7f000744197e4157d41103408000017c02d7b0003000000,
0x400000000001e00000001a146c006819f6799d000230a0d40019c66c006699966197000a81e85134d96468d2344d00011929ca6000cf0011845d16000a5454001e4000000000000001951a07819c00650a428ca2000ce45000000660019364991000a144c00001121dc0000000000cd444cc64000,
0x5b5001b41fdb3000006c9266c4ad000001a40000125001b0149af0007e1f40000000000ac6b8ab000000007c6b40009007491233585f6b0d52a8a91ec0048815001ab485aa6a52047d1e47400065a8001a70011c00000000000000069818695a4001a300000000000000007c00000000000068800,
0x4b6000002d52c000401b8db3688b069c400000229c32d000224b300088001c21548700000704b200000219c0215bf1b4b1000b000000180d9001be00000210006f46c20c0000000000296f06b36000001bb081ba20881150806e4000fd2b4a9b8000af00000001292b9b74a05349c6a6d80035c00,
0x5d5000000000000000001d400000001d374800001d1741cf739cd73000001cb72800001c94c9c871dc61c00000027000000000411531000000d800000000b5300012f00000110110d4000006f000000b000000000982b0012e0000010c2510800000004b40000021058340000000008714001042a,
0x48f7a94250540385e94fd3e4f4e07a1e779800000000000000000000000000000000000004f0df7940000000000de7900000000000dd4ed3a4e5384dd3678c8e234dc4d5e2785342313304056001e01c5df779dd00000771db769d9000007600f0140c00000049d7001d600000000000000000000,
0x54751945000007f8e5118582e4b87f46100000000000000000000000002dce47f1fb7e9f97e1f77d857000000000000000000007d5f47cc0000000001f27c40000000001f000000000000000000000000000000000000000000000000000000000ddef7b8e3511ed7b1eb00000388000000000143,
0x4000000000000000000000000000000000000000000000000000000000000000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009180e0200000164730ba011c84811c9000200529ff52548,
0x40000000002070000000000000000000000000000000000000000000000000000000000000000081800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008140000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000002e84a0000082400000000000000000000000000052c0000000000000000000000000000000000000000000000000000000000000000000000000000000049000008200000000000000000000000000000000000000,
0x12ec4b0000082800000000000000000000000000000000000000000000000]

def w10_p : List Nat := [
0x40003e4c1ca0745a5406ec0003e081c9072da5406ec0003dcc1c80725a5406ec0003d8c1c704c5a5406ec0003d4c131077a0d306b40002c141c607760d306b40001a941c507720d306b400008dc1c4075a0d306b400069501bb0719a500714d2206b5a53071c0060044e3a06eda5504c5ea201c011e075cf520711fba077c236076da430731a490721a4b0729a450735a470739a4d073da4f0741a570748000834c1ad,
0x4699041c6970170695016c693016941205fcaf9047c6a3022c6a1003dea201c0233000c6a50714f930728fa2072c2370710fb206ec0007eed872618817f000869f00f069700ec69500e869300e469901c53b2001c2380000235009869d060069b05fc6a3022c6a1003dea201c0233000c6a50714f5304c42370710fb206ec0007eed8722be141205fc1d569501bb0000fb206ec1d469501bb0000fa2072c1d369501bb,
0x41c9834c1ad2c141c60001fbb2be8132000869900b8697011c6950118693023d3b2001c2380000235008069f07c869d07c069b07bd822067caf802ecaff0480af70478af50474af3047186205fc233000cafd0178afb06ac6a3022cb0304cc6a1003cb0104c9ea201c06a50714f5304c42370710f63071e0d306b4b050718fb206ec0007eed87205fc02f1a700021a6c1044fcc010500803508d000008e406f1a7c05d,
0x4afa04c8af90350af702a4af502a0af301e987205fc6a1003c6a3022dea201c06a50714f5304c42370710fa2072cf7307220d306b40007eec070000869d05c4697011c6950118693023c69901c469b08013b2001c2380000235010c233009469f07d1852046d8430688afc02ec6a3022cb0304cc6a1003cb0104c9ea201c0af301e8af502a0af702a4af90350aff035587205fc6a50714f5304c42370710f930728f82,
0x4f5304c40006188697060000008d403508e4007500c1024ecc03a08cc02c08dc1c43e881cb3d4c13100018621a5417f000023500d4239001d40304053b300e423300b02370710fa2072cf5304c4000618869305c41da7eec07000009eb04cc1d97eec070000058b04c81d87eec070000011f022c0021a6c0fe1a5c0471a540461a4c08f1a640714ec800708e000008cc02c08d40421a7c1f31a741f1618c1a860c81a1,
0x4007500c1054ecc03c08cc02c08dc1c43e881cb3d4c13100018621a7c1a10000235004023900b53f200bcafd06a423300b02370710f930728fa2072c000618869d067c00008d402408e40074f480c44ecc0fe08dc1c43dcc1c83d4c13100002321a6c0fe0000235005423901c53c200c4af9047c23300b02370710f63071cfa2072c0006188699047c00008d403508e4007500c1034ecc03b08cc02c08dc1c43e881cb,
0x40611194094118c093478814c232418b001c00b11c4004000c03e0001ea235ccd223588d835909632053000811bc14c119c09111940e6118c0e511a404546080ab0020005001405311b40f211ac15b001c00b11c4004000c03e0001ea23488d8359088c8478814c002458907fc581051c120000411d02cc587030c57f027057d026c57b026858b04c811f022c0003a289e027a0582161011a4bac1a2000023500d4239,
0x400e230c03d2314032231c021232401b233c0300001ea235ccd62590cd53232812900204690564467015c46502e046302dd1d304a4008001400501f446f079046d078c46b03715f201d48c800308cf03288c7043c8c504388c30629632053000300f88cd013c8cb0138007002c47100108d100380007a88d733488d323588d83590815903b846c002046b03c51c306d51d202b8004001400906e446f03cc4690254467,
0x40ad00240b7474c0ef00000062308d73001046302dc00811ac14b119c05711940b8118c0b711a404546080ab0020005000c128001406811bc0de11b40dd58cc09f5808063001c00b11c4004230c03d2314032231c021232401b0001ea235ccd223509643232c14b002046d0568467015c46502e046302dc469011446b03911d304a4008001400501a400306c446f04ed622019161303208cc0030007002c47100108d1,
0x563202b800402e11d302f48d10039ea3004400701488c300f48c500c88c700848c9006c8cf00c00003588d73590c465056c00c2334064232c09f588c06958c80ae00100b7474c0ef234400e7a8c011001c052230c03d2314032231c021232401b233c0300000d6235cd643118c0ef001400302b4009015d1d303c000000188c635cc004119c15a001400302b400902e11d302f400000188c435cc00411940b80014003,
0x49df064971a01942370710f820724f5304c4b0202b858b04c9fbb01c000035889e816209e304840bb02ecb01038caff07ecafd07e8afb07e4af907e0af707dcaf507d8af307d46a207f0b05071a0d306b5fbb01c00002c080ae00308cd01908cb027d62301a563202b800405691d303c08d10039ea3004400701488c300f48c500c88c700848c9006c8cf00c00003588d73590c467027c00c2334064232c09f588c069,
0x40880468001047405f396c01e60cc0425c6806504840bb5d2c0ce3ec81bb2c080ae3e881cb047c08b3dcc1c83d8c1c73d4c1310000d6227a0588278c6a108d458103c00581a8006008e00002c041a608cc02508d40406148018610c017604802239e808739ac0b138e80284b6c16d4b280984a6c0621608009160414715fc14615f414515ec1447a8c011001c052161408e161c0e127840765c2c111276c1902774191,
0x49e816206a108d411b35cc57b059000915fc16615f416515ec164162c1320000588161058616085804b2c147081846800208cc00308cb052c467027c465056c46303bc8cf00c08c9006c8c700848c500c88c300f56420564d82005941200998730018e9b006446f012846d012446b01212fb03f047100108d10039ea300440070148d2300713b300a4d3300493c30054d43004d3d30090d7201cd40200d58630050e8b,
0x41322c080ae3ec81bb3e081c93e881cb047c08b3dcc1c83d8c1c73d4c1317eec0700000d6227a0588278c6a108d405204a48cb052dea3004400701480003588d223508d73354d643052c016360c1595048026590c0ef61cc00611880083a6c01911bc209119c204119420311b420811ac20711a42054bec04b11c40047a8c011001c052348c01c4ecc02934cc0124f0c0153ec81bb2c080ae3d8c1c73d4c1310000d62,
0x411d27812fa0338147161c168160c0371614038000058016212fa4b2c0bb002457f013457d01312fa0064e9a001987200994130058d830565643052c57b0590d5200353e200ad843005ce6b02c12cb051c58103c0d7201cd40200d58630050e8b022011a000411d017ce5b0078d43004cd330048d23007183301093d300913c300553b300a5ea30044007014971a019574b033858502385870384583038012102ec58b,
0x410608cc12f1a7417d1a6417c2bcc07a2bd40a82bdc0a92bfc0d51a941c508dc1c43e881cb00018733a2c2341a8140203c000008cc12f08e4058500c07308dc1c43e881cb000023435c8b001a840e1002457f027057d026c57b02692ea0224587038574b03389e200689e5019972a02152cb02ec9e701409df03449dd03409db033d75a00fc58500e058300dc58b04c9fbb01c09eb04cc00039ace8b3a6c58027a0588,
0x41c727ac1337eec0700001873047572b5c28585040802238e80d7604c0b55be80cc4ec801c2c080ae3d4c131000011d27a46a108ccd2304040021a641071a7417750480444f8802a08c80001a8c0b608e41301a7c1051a6c1041a5c1031a541021a4c10150080f03e881cb2c080ae834c1ad08dc1c43e081c93ec81bb1a941c50000e8b61cc2341a800f0000869f01c8697011c6950118693023c238000069b03f86a3,
0x587315e857c15f85860480582047572b5c281020078e5a017d833010571a03353d2004cd42052d6420564d230404d820058d63002941201113f300d0d7203842320000b01015823904b13c303fc6a003c0235010dea30154d52019cd33028185200609e80068e8a02cce7a02189e302392ea03092da02649db02849dd02889df028c9e501989e701dc9e101d8b0202b8f730720fb206ecf93072823707120d306b4f63,
0x40a15ca80850470001046c0b0160c09815ec04b15f404c15fc04d161c05908dc1c43d8c1c73e081c9162c1327eec07027ac1332c080ae047c08b000058061cd2fb0480e6b4b281020024589050c58507a457b012c57d013057f0134587016458b04c9fbb01c000016012fb16089e1040c01a27a4036278c0e2162000916141022784076276c0a127740a2277c0a32794066279c07727ac1337eec070162c1320000580,
0x417f1a4c17108cc02c618c0143a2c0f03e081c91a941c508dc1c43e881cb2c080ae000187339ac2341a80105000023300cc23901b93c200493e203142370710f63071cf82072400008d182334ccd531a84104000023300cc23901b93c200493e203146a003c0e8a02cd2ea0308584002458900d8d52019cd3204489e800689e1040c23500818220074e4a01ac9e3044570a04089e701dc9e501989df028c9dd02889db,
0x4e5a03618420695ea30154b0202b8f930728f730720fb206ecf82072423707120d306b4f63071c00061cce6b27a52aa4aec11d03fc14b59081590001ea234c8d733488d53360cd42358811101602380000b01068c23300ccd5304113c20048d320449822007570a06f02370710f63071cb0202b8000610c9e94aa811d08d06a1392c10703193e301b86a20008238000069b03f869f068469d067c699047c6970600695,
0x400a350c01334cc012348c01c50080354fcc0104f4c0244f0c0154ecc02908d000008e406e4f880c508cc02c3e881cb3e4c1ca3dcc1c83d8c1c73d4c13108dc1c43e081c90001ea2354cd8361886a1031401839e8054614c0345ce80a44fc800a3588111350c0133608016354800d4f4c041348c10150480444f8802a35c80e108c80002c0405608e412c4f0c0ff34cc0a05c2c06b392c1071a8010508d404260c801e,
0x411205f940200d46a2000823404146a1031469b03f869f068469d067c699047c697060069505fc69305c423300b18630050d8201e4d52019ce8b02c975a022972a01b011a000411d03fd2eb03052ba03012ab03e4582002458900d9ea3015457b012c57d013057f0134587016458503ed2ca040812102d1872008cfa2072c6a50714b0202b811f022c58b04c9fbb01c00001600e9b4bece6b27a40ff0444d7201ccd63,
0x446e35ccd533508d6234c8d23590c147000023300a8239023d3e304002370710f8207240002bc82341a4c08f00689e707b89e507b49df07b09dd07ac9db07a89eb04cdfbb01c000027809e8278858904bc103160c1e87eec07000005804bec9e1040c009160c0e016240e2162c1327eec070000058015e857c15f85860480584278c12c000869f0684697060069505fc69305c46a507140001a806981a6869c1a89862,
0x4d4234c800211a41510014005014c00901451e3018519303a800300f80000018d8334c9642119c1640014005014c00901451e3025119303a400300f80000018d8334c964211941590014005014c00901451e3024d19303a000300f80000018d8334c9642118c14d002046b053446901151920144008001400501a000301ed602018d5e302788ca04a4467027c465056c46303bc8c9006c007002c47100100007a8846c,
0x4463039400c233c14a23240dc231c13a2314139230c138234400e232c04e233404f00009e816205832795ea2590846b037000c233c14a23240dc231c13a2314139230c13811a800811a4151119c1641194159118c14d000c03e233404f232c04e590c1473488111001c00b11c4004234400e11b40b911bc0ba00009e816205832795ea235ccd53360cd423588d32051c00500240ac001407c468c15146480920000006,
0x5ea211b046e350846a230c138001400502a80090115183039c468002046704e046503984630394d22053163303295e306108ce0030007002c47100108d100388cb01388cd013c00300f80007a8846c11b8d73360cd62590846a23208c623108c202a80aa001015a460c091000000635cc8c65788d23119c13802a800402e118303980000018d7323115e2348c46503980aa00100b7460c0e5000000635cc8c25788d23,
0x40e502b000802351a30540466002046503984630394d22053046904d9633043d5e30608007002c47100108c304e08c504380007a8846c11b8d73360cd42358964211a88c702b00ac0020134468c14f1190008118c0e5348814c11a4135119c08c58cc10e578c181001c00b11c4004230c1380001ea211b046e35ccd833508d62590846a231410e02b000807811a305384620020467036c465078446907884710010000,
0x58531a8423802a81af0020137464809211a00b8119c0e523200aa231c0ac231410e230c13811ac0dc001c00b11c400411b40b911bc0ba00009e816205832795ea235ccd833508d6234cd64202a800811940b8118c0b70014053478c0e6000000611c046c11b8d73360d64211a88c2231046611a00b800204650250463024c00011c046c11b846a1198468478c0e6014c00405691e301840000018d73360d6422318467,
0x58730480e6b27a0588160c9e502a800811ac0ed11a4045470812700200050014068000c07b5808063578c09e348814b2328129119c09f119415b118c0ef232401b59080aa34c8147358c00a350c0133608016354800d4fcc0344f4c04150480444f8802a35c80e108c80002c0405608d4042001c00b11c400411b40b911bc0ba7a8c00f3e4c1ca3dcc1c83ec81bb3e081c908dc1c4834c1ad00009e816205832795833,
0x412c27a40ff16140fb4b2810261c802315ec04b15f404c15fc04d161c05904840b427841033d4c13108dc1c43e881cb3dcc1c82c080ae047c08b27ac1337eec070162c13200005803a6d2fb39ac0aa034cd220274b0001613b2001c23802a86a004142350109813009d85200618320078e3b01a8e7a0150e5a036011c000411b01b173a01e172b01996fb063d29b01892ba0300f5304c4f730720b0202b811f022c000,
0x446400211d202b446302dc0020014000001847011b046e35cc46a230846611a000800100ad034cd220274b0001613b2001cf5304c400060486a108e40ac034cd220274b0001613b2001c23800006a0041423300b02350109813009d86300518320078e3b01a8e8b0224e5a036011c000411b01b174b029572b01dd6fb032c9e600689e502a89df04f89dd04f49db04f12eb03052ba030129b0188582002458904bc9e3,
0x48cc230846902e007523200b757cc07d00100ad0024081478c0e6001c00b11c40040001ea211b046e34c8d5335ccd8223288cc11a88c2119846802b400c233c0c9231c10a2314185584807e46cc0eb118800811940b711c4004234400e0001ea211b046e354c8ca233046a230846611a000800148c802dc00c233c0c9231c10a584807e231413446cc0ec234400e0001ea2354c8ca23308c20020005232046502dc0bd,
0x414b35c8073354800d358c00a350c01334cc012348c01c50080354f8802b4fcc0104f4c0244f0c0154ecc02908d000008e40ac11bc0ba11b40b9234400e001c00b7a8c00f08cc0253e881cb3e081c93e4c1ca3dcc1c83d8c1c73d4c13108dc1c4000184227a0583162181261889e51a8403500308cf03288c904dd63204a000902ac00205448c704d88c504d5183039c007002c8d100380007a88d2234c8d4235cc8ca,
0x411d02109e303809df04f89dd04f49db04f12eb03052ca026129b018869b03f82330095843005c9eb04ccb0202b811f022dfbb01c0f8207240003a6c1202780e6a27a058300d400708e00b64ecc1722c080ae834c1ad3d4c1310000e3a1a8c07300308cf03248c901d561201f95f301f400400148c70234003049400902ac8c502311b302f1183024446602b446902e08c304e046b03708cd013c8cb0138d830445643,
0x412c162c132000058015e857c15f858604809e027a058216100ad010c23403c18520060e8a02cce7a021811c000411b022975b01409e600689e505089e302389df05049dd05009db04fd2ea03092da0265872008cf930728b0202b811f022c9eb04cdfbb01c00003a6c12027809e81a8058502ac0731a881121a840351a7419f1a6411f279001a618c014279c050604c0273a2c0b25d6808a38ec01f0468001162412f,
0x4e9b048023227a46a14b6d75a022800008e40ac08d4043604c027614801838ec06a39e80860470001046c08a5d6c0505bec0cb279801a1a800ab2794142278c08e277c1412774140276c13f4b680994a6c0be16100ad160c03515ec04b15f404c15fc04d161c05904840b4278410308cc025610c01739ac0aa08dc1c43e4c1ca2c080ae047c08b27ac1337eec0703e081c900005803a6d2fb27a003504bc58800249e3,
0x4111354800d39ec018358c00a350c01334cc012348c01c4f8802b614c0434fcc0104f4c0244f0c0154ecc02908d000008e406f50480c736080795d6808a08cc0257a8c0552c080ae047c08b3e081c93e4c1ca3dcc1c83d8c1c73d4c13108dc1c43ec81bb0000e9b048184227a46a14b6c086010d85200602340000e7a0218239016011c0004b01048811b0228d83029d872008cf930728b0202b8237071011f022c000,
0x41c53e081c93e4c1ca3d8c1c72c080ae0000e6a1a80235021802b08d00004f8c00d08e40ac354c194604c0275cac1be38ec01f046800104740844b280984a6c062160800916140994b6c08615ec04b15f404c15fc04d161c05908cc025610c01739ac0aa162403627a003504840b43e081c908dc1c42c080ae047c08b162c1327eec07000005803a6d2fb1a840350220e8a005011a000574b0299862031411d0218d73,
0x46a008d007a00086a3042069d067c69f01c8697011c695011869901c541301bd86300502380000693023ce8b03c023502186a100d469b03f82330095843005ce6b02a8af301e8af502a0af702a4af90350aff0355872008c6a50714fb206ecb0202b82370710f8207240001600e9b4bec03500086a305e469f05e069705d869505d4693040069d00bc69900c53e200ad3f300413c3005469b03f82330095843005c6a5,
0x40b608e40074ecc0291a7402f4fcc0101a640314f0c0151a6c0c44f4c02408d007a7a8c055162c1327eec070047c08b2c080ae3dcc1c83d8c1c73e4c1ca834c1ad3d4c13100005803a6c6a027a41200228108504c06f1a8800208e00001a6c0fe1a7c1a11a7419f1a6411f1a5c1801a5417f08cc025618c014610c0171a4c08f3a2c0f039ac1052bcc07a61c80233ec81bb1a941c508dc1c43e081c92c080ae0000e9b,
0x4091001c00b234400e232c04e233404f0001ea20020d63348d642119c08e0024587030c57f027057d026c57b02692ea022574b0298d730444d52019d72a0214d8201e4d430334d330280d230330d6302912cb02ed75a00fd71b017d70b01ad6fb035d73b015058900d811c000458300dc58500e011b00652fb00d4e6a0218e3b00898130100e4b00758230080e5b00798330108e7b0061853010ce8a005186204486a3,
0x446d03c91e306e11c204980040014003035962302604670238007002c47100108d100380007a88d820020d63348d64202380ed11a80910000466470c47011b846c0244187230800c232410b231c189233c10d2314188232c04e233404f00008d05909623026000811a41571194155118c1540000470119846a11b846c470c09100308cf04348c9042d6220498004001400306b08c702348c502308c3036d1c30559183,
0x48cf00c08c9006c8c700848c500c88c300f56420238d2202fcd6205bcd42058c0090804d8303f4588002458703e857f03e057d03dc57b03d92da021d2ba02bd29a00a12aa020c12002288d10038007002dea3015458300dc58500e12fb00d4e3b00898130100e4b00758230080e5b00798330108e7b0061853010c23401e858b04c8b0202b8f930728f730720f63071cf5304c40001600e9b1a809e9010809111bc158,
0x40b61a7402f1a6c0c4392c01d1a6403108e400739a80864fcc0104f4c024608c0204f0c0154ecc02908d007a046c0194bec035047c08b2c080ae834c1ad3d4c1313e4c1ca3dcc1c83d8c1c700005803a6c6a00108009161c0fa15fc0f815f40f715ec0f6160c0371614038162c13200005804be85884aac09804bc9e303889e1050dfbb01c000027a0589022800c2334109232c10c580812458880d60008005001407f,
0x541301bcfb206ec00061cc6a108e405801e09e4006973b01509e30148e7b0060d630029853010d3f3004058902289eb04ccb0202b8f9307280001a849e804749da27709de27809e608d40430338e8a0050e6a005d86200b1842009458902289e1046575a00fd2fb00d4b0202b8fa2072cf8207240001600e9b27a011d08cc02c01d89e0033970b01ac11c0004121020d2ab026058902289e90108e8a005186204486a3,
0x53f300d18520060e7a021d2db02192fb00d46a0010858b04c8b0202b8f730720f5304c4f930728fb206ecf8207240001600e9b162023335cc12134c858615f80a9002457d03d457b03d058300dc58500e058b04c800016012fa162058615f929b02a014d590c0ef000000635ccd8334c8d62118c099002458705b857f05ac57d05a857b05a458300dc58500e058b04c800016012fa16212db0218122360c0c72c00058,
0x423400b0111350c013348c01c4f4c0414ecc0b560c801e604802239680af38e80284aec1614a6c0967a8c00f354800d4f8802a360801650480443dcc1c83d4c1312c080ae3ec81bb3e081c900006a108ccd730484d32358857f02a800915f416015ec15f4ae80af396c01e60cc0414f480133508111348c01c4ecc0b5604802238e80284a6c0a8160c03716140387a8c00f354800d4f8802a36080165048044358c00a,
0x401c4f4c0414ecc0b560c801e604802239680af38e80284aec1624a6c09716180a915fc0aa358c00a4fcc034614801839e808734cc104608801d392808304800013608016354800d047402c50480444f8802a35c80e108c8000046c0197a8c00f2c0405608e405861c80231a800424aac0984b6c086162408a4bec0353dcc1c83d4c1312c080ae3e4c1ca047c08b3ec81bb3e081c908dc1c4834c1ad00005803a6c9e8,
0x574b0298e8a0050d7304458620315ea3003cd2300713b300a4d3300493c30054d43004d3d30090d6300293f30040b0202b8f930728f730720f63071cf5304c40001a849e90474d8308d52ea354c043010c9e701409e104649df03449dd03409db033d75a00fc11c0004121020ce4b0075823008023400b12ab0260589022811b00652fb00d46a0010811f022cb0202b8f63071c0001600e9b27a002c0444d43004cd23,
0x4f930728f82072423707120d306b40003a6d2fa1a849e94b292aa4ba811d00e001e396805f60cc0415c680cd4f480132c080ae3dcc1c800006a127a411d08ccd43010c04335480ab00006a127a52ca4ba811d360c23500e0009161c0c315fc09c15f409b15ec09a160c0371614038162c13200005804be85884bac037005d84200ace6b02153e3003572b019cb0202b8f8207240001a849e94b2811d08d4d5202ac089,
0x40873928083048000104740384bac0374b6c0864aac0984b2c0bb046c0194bec0352c0405608e405861c80231a8004227a002c3e4c1ca3d8c1c708dc1c42c080ae047c08b834c1ad00005803a6c58800e001839e8054614c0345ce80a44fc800a3588111350c04334cc0a05c2c06b392c107354800d348c10161080254f8802a35c80e108c800008d403836080795d6803f7a8c00f2c0405608e405861c80232c080ae,
0x4fb206ec6a50714f63071cf930728f730720f5304c4000160023527a412100d40284a6c0bf38ec022348c01c604c0404ecc02908d000008cc044504c0160480036360c0fd162003827a002c08e40581a800424bec03561c80232c080ae3d4c13108dc1c43ec81bb7eec07000005803a6c02c02a4587052457f02a89e70294d630028d33004974a04613f300d13c300ccd7203842320000235008185200618220074e7a,
0x41c73e4c1ca000058008d49e900d400916240bf161c14915fc14615f414515ec1444a6802816141fe160c14838ec022604c040348c01c4ecc029278c0655c6c113350c0134f4c02427940785cec114358c00a276c0cf27740d0277c0d1279c0505d680a736080161a800021a5c05c1a7402f4fcc0101a6c0fe08cc0031a8c0741a5405b1a7c05d1a640314f0c0151a4c05a504802661cc0063a6c02c162c1322c080ae,
0x40b239ac0b07a8c00f3e081c92c080ae00002351a84d834b292ea046c0380034d5303153e200ad8630051843005ce8b02c8e6b02c12eb00dd2cb02ed2fb036458900d811a000412100d411d01b575a029dea3003cd8200586a00008697017069d00bd3f3004069b03f8233000c6a301d0695016c69f017469900c53c30054693016941200998730018e9b00b0f820724b0202b9fbb01c011f022cfb206ec6a50714f63,
0x40207a8c00f3608016278c052162408a27a4035358c00a1a800021a5c05c1a7402f1a6c0fe08cc0031a8c0741a5405b1a7c05d1a640314f0c0151a4c05a504802661cc0063a6c02c4fcc01027ac1332c080ae3e081c9047c08b3e4c1ca1a941c53ec81bb3d8c1c7000058008d41204be803700689e701dc9df028c9dd02889db02849eb04cc00027a09e227909e05cac0420034d5303153e200ad8630051843005ce8b,
0x4697017069d00bc69b03f8233000c6a301d0695016c69f017469900c53c30054693016941200998730018e9b00b13f300409eb04ccb0202b8f82072411f022cf9307286a50714fb206ecf63071c0001600235048003700689e702949df045c9dd04589db045574a0224e8a00518620314d5200353e200ad843005ce6b021572b01089e101d89e5034970b01ad75b01b411c000411b00e12eb00dd2cb02ece4b0075823,
0x4693016869d00bc69900c4e3b008941200993f300413c30055813010069b03f8233000d8730018e9b00b058b04c86a50714b0202b8fb206ecf930728f63071cf5304c4000160023500d401a279c0a5277c1172774116276c1155d280883a2801461880c5354800d4f8802b610c01739ac06c5cac04227940d25d6c0d90468001278410304740da4be80377a8c00f3608016278c052162408a27a4035358c00a1a80002,
0x560204916220358002001400501fc8cf00c08c9006c8c700848c500c88c300f564202388d10038007002cd83031cd6205e8d4205ccd2202740090809ea3003d3b2001d3d204b53f204b941301bcfb206ecf930728f730720f5304c400008e46a100dc00916140be161c05915fc04d15f404c15ec04b4a680284be812b160c1480480037278c052162408a27a4035358c00a1a800021a8c0741a7c05d1a5c05c1a5405b,
0x41b0119c05711a404547880810020005000c07b11bc0de11b40dd578c09e2328038001407f232401b231c02111c40047a8c011001c0800000d633608d23350d64300f40ee11b00e6470c1b6119c05711a404511ac0e447880810020005000c07b11bc13b578c183233000c11c4004234400e7a8c011001c080230c03d2314032231c021232401b233c030001407f0000d633608d23590c8ca00e000c2334109232c10c,
0x4060162408a2c040e31a880021a840371a7402d2bf405e1a6c0fe1a5c03b1a5403a1a7c03c1a6402e1a4c0394ec800708e000008d403508cc00361cc0063a6c02c834c1ad1a941c53d4c1313ec81bb2c080ae08dc1c400005807a889e8013000811bc0f311a4095119c0611194094118c09311b41fd11ac0e44788081002008e233404f232c04e11c40047a8c011001c0800000d633608d23590804b054846a03991a3,
0x4005000c07b11bc0de11b40dd578c09e350c03d2328038001407f232401b231c021590804b39681744f4812d3a2c106500c13004840901a880021a840371a7402d2bf405e1a6c0fe1a5c03b1a5403a1a7c03c1a6402e1a4c0394ec800708e000008d403508cc00361cc0063a6c02c11c400427a004c7a8c011001c080047c08b3ec81bb2c080ae08dc1c41a941c53d4c1313e881cb3dcc1c80000580358cd82348c038,
0x411c000411b06e96fb0440d2300e058900d89e80131ea300440070200e3a01cc12102406a200086a100dc69d00b4afd017869b03f869700ec69500e869f00f069900b869300e53b2001c238000023500d4233000d8730018e9b00b011f022dfbb01c0fb206ecb0202b823707106a50714f5304c40001600d633608038000411d070811b06f574a046171b044cd7206dd1d303c446a03984690114467015d1e20204008,
0x409615f40f515ec0f4162c1320000580162129b00240a8161c09715fc0964bec0d94a6801f0468001047406d16240365d680a738e807304840901a880021a840371a7402d2bf405e1a6c0fe1a5c03b1a5403a1a7c03c1a6402e1a4c0394ec800708e000008d403508cc00361cc0063a6c02c047c08b7eec0703ec81bb2c080ae08dc1c41a941c53d4c1310000580360c9e900f40a8161c09715fc0964a6806a4bec0da,
0x418e277418d276c18c278419327940d2278c1955be806a5cac1bf5d6c06d0470001046c01f4a6c009162408a38e807339ac0c64f8c06e04840901a880021a840371a7402d2bf405e1a6c0fe1a5c03b1a5403a1a7c03c1a6402e1a4c0394ec800708e000008d403508cc00361cc0063a6c02c27ac133047c08b3ec81bb2c080ae08dc1c41a941c53d4c1313e081c9000058027a00450024587025c58502f8583018857f,
0x40004aa8035057058000240004a6c02c02192fb03692da070411c000573b045011b007cd6300e129b0024d8300f458900d89e801141210240e7a05ece3a01cc6a200086a100dc69f00f069900b869700ec69500e869300e469d00b53f204b93b2001c238000023500d469b03f8233000cafd01798730018e9b00b011f022dfbb01c06a50714f930728f5304c42370710fb206ecb0202b8000160000900689e7032c9df,
0x419a2bfc19b1a4c08f2bcc19608d40401a941c53e081c908dc1c43ec81bb2c080ae4bec0454b280363d4c13100018135d6811d016415e4aa80350000585013c0f94aa8035000058301381e77eec070160000900009df01341e67eec070160000900009dd01301e57eec070160000900009db012c0fc160000900012fb0114170160000900012ea00f416c160000900012db00e0167160000900012ca00d815d1600009,
0x41105d680595be806a0470001048402508d4040604802208dc1c42c080ae4a6c02c047c08b3d4c13100009e90468e3b017800008cc02508e4058610c0171a8007a61c802339ac0b13a6812b08dc1c43e081c92c080ae4b280364bec0450000234048402500086a3031869f01c869901c4697011c69501186a100dc69d00b53e301b8238000069b03f8233000d8730018e9b00fce6a0210af5065caf70660af90664afd,
0x40230060e7a015185300d173a02913f20028d620444d330048d5200353c300ccd43010d3e200a8d7203842320000d8201e4b010158239016175a00fc6a001e9872008dea30154d2303316fb035c23500818220074e4a020811c000412100a0e3b0178b0202b8f930728f63071cf82072423707120d306b52fb01152aa00d411f022d29b00b000027a411a3a6c0230000233040423901606a001e9872008ce9a01b4d22,
0x4e9b00646a50714f5304c4fb206ecb0202b92fb01152db00e129b00b0000046c6a008e4038000869900b869f01c8697011c69501186a100dc69d00b53b2001c238000069b03f8233000d8730018e9b008c693023c2350080aff0680afd0468af70678af50674af306718220074e4a020811c000412100a06a301cce3b017929b00b011f022d2aa00d4f63071cb0202b8fb206ec2370710f5304c46a5071400027a411a,
0x41c73d4c13100009e9354c01c000869f01746970170695016c693016869d00bc69900c541200993f300413c30054234000023900e06a301cce3b007c69b03f8233000d8730018e9b00646a50714fb206ecf930728f63071c2370710b0202b92fb011529b00b0000046c6a000bc0021a7c03c1a6402e1a5c03b1a5403a1a4c0391a7402d4ec80071a8c07338ec01f2bf411b614c1a739ec1c01a6c0fe08cc00361cc006,
0x46a000bc233000d8730019813009ce9b0064e3b007c11a008cb0202b8f8207242370710fb206ed2fb011529b00b000027a401c022174b0298e8a0050d7304458620315ea30154d2300713b300a4d3300493c30054d43004d3d30090d6300293f30040d8200594120098234000023902b1813009ce3b007c233000d8730018e9b00646a000bc11a008cb0202b92fb0114fb206ec237071129b00b0f930728f730720f63,
0x41bb08dc1c44a6c02c3dcc1c83d8c1c727a401c16240231600009000011b590801501089e501989e1037c12100a09e30148d6300293f30040234000023902b06a000bd813009ce3b007c233000d8730018e9b00649e90070fb206ecb0202b92fb0114237071129b00b0589008cf9307285800025fbb01c0000046d72b00a408a27a401c0000589008c01739ac06c610802b5cac0674f8c00d354c01c08d000008e40ac,
0x400f1a8002f2314032231c021232401b233c030590801527a401c162402316000093dcc1c83ec81bb2c080ae4bec04508dc1c44a6c02c3e4c1ca000011b00140240020469054446705904650564463053400300f8007002c471001046b012046d012446f0129ea3003cd3300493c30054d43004d3d30090d8200594120098234000023902b1813009ce3b007c233000d8730018e9b00646a000bcb0202b92fb0114fb2,
0x404a7a8c00f358c00a4fcc0103608016504802608d000008e40ac604c02738ec01f08cc00361cc0063a6c0191a8002f00140242c080ae4bec0453ec81bb08dc1c44a6c02c3e4c1ca27a401c16240231600009000011b119801000308cb018c8cd019160301a162301a48d10038d6300293f300408c304e0d43004d3d30090234000023902b1813009ce3b007c233000d8730018e9b006446b012046f012846d0125ea3,
0x4023047c08b046c00b4b280360001ea2360cd5339a800f00140030494009015d1b302f0466004000500908c700856420054d5200353e200ad843005ce6b01b172b00a42340000007002c233000c23902b1ea3003d8730019813009c6a000bce9b0064e3b007cf820724b0202b82370710fb206ed2fb011529b00b0000046c00b039846902551e204a80020014009049d1c30244007002c471001046b012046d012446f,
0x41a2047000127840df04840b139a800f35481b25848186232800c35cc09f233c030232401b5908053231c08d231408c230c0db478c061234400e2334064588c06927a401c16240233d8c1c72c080ae4aa80354ba803d160c04e161404f046c00b047c08b7eec07016000094b280360001ea235880080014d83119c00f00518620314e8b070c6a001801200004b01069011d0211843005cb0202b92ea00f49e90070589,
0x40233d8c1c72c080ae4aa8035047c08b046c00b4b2803600000063588005360c46639ac010056d642014c46400211e30398469024919301f04630264d330048d7203853c300ccb010158232000023900dc471001046b012046d012446f0129ea300442350080f63071e0d306b423707109e90070589008c58000240000018d620014d8311998231a8401003846a001802350080b0106a982200758620484e4a0208e8a,
0x4000618800b02112ca00d811c000400039a801702092aa00d411c00040003928014068811b002c9e90070585013c58301392ea00f49e100540003a2800b000411b002c11f022c12100500000470001037c5800025fbb01c012100500002784015010181200882340094e3a00a0f5304c4b0202b929b00b00000484014048cb00018187304146a1004023500818220074e4a020811c000412102c5ea300449e90070589,
0x4e6a005d8220050f63071c235008023707100000018005360cd62003c1232c0006061cc10527a401c162402308d402039a80170001ea2360c6a0008408f2bcc01908d4020000069300640203d8c1c760880140000235008011a60880140000afd007c120618800b0000aff002c11e618800b0000af7007411d618800b0000af5006c11c618800b0000af3006401d2c080ae3928014000182200501212c080ae3a2800b,
0x49e200689e501e173b0150e7b006185300d13f20028d62003c9e7014175a00fce9a0019872000c232000023900dc6a00085ea3004423500802370710f730720b0202b811c00049eb04cc9df01352fb0114fb206ec9e100549e900709db012c9dd0130f930728589008c58000258220050f63071cf8207240000018005360c467003000f11980100024051464c07c34cc0124f0c03308c800008e40371a800217a8c011,
0x4001277404c276c04b27a401c2784015277c04d27ac1333e4c1ca4bec0453d8c1c760880143ec81bb3e081c908dc1c408d40201624023160000900000060014d83001800c23340c8233c030584807e5908164231c08d231408c46cc0bc234400e354800d4f8802a232407557cc07d0024051464c07c34cc0124f0c033230c13811ac04811bc04a11b4049232c063580c068350c0134f4c04160c801e396805f5c68065,
0x4d821a8400a002046503b046303ad1b201f961303208cc02dc46700308cb018d60301a08c304e0d43004d3d301058320078e5a017d71a01949e200689e501e173b0150e7b006185300d13f20028d62003c009014446902488c901d49e7014119301f15f301f575a00fcd330048e9a0018d5200353c300cd872000d3e200a8232000023900dc6a00084471001046b012046d012446f0129ea30044f730720b0202b811c,
0x446902544670184471001046b012046d012446f01289e90070589008c58000240007a891e300380021a6402e1a7c0721a5c0471a540461a7402d4ec800708e00001a6c0fe1a8c0e308cc0032c0006061cc1051a4c0191a941c52bfc00b2bdc01d2bd401b2bf401f3d4c13108dc1c408d4020834c1ad3ec81bb27a401c162402339a80170001ea21a8000c01102320001413005823900dcfb206ec23707102350080000,
0x4e9b001410408d402034c80056088014354800400006a100101b300180040000d5200101ae00180040000d320014008119c0ea11940e9118c0e811a4153464805146cc1b40020005000c12a478c00e34cc012354800d4f0c0334f8802a001400608c8000360800a08e40371a8000c11bc04a11b404911ac04811c40047a8c0113d8c1c760880143e081c908dc1c408d40201600009162402327a401c000000600100e6,
0x423800000001a5c0080118af5006c23800000001a5400700b4afd007c23800000001a74006001cf5304c423800000004ec80030088b0202b9813000400038ec001000023500802370710233000c00008e000003f8233000c0001a6c005016411c000575b0014000604c001000cfb206ed873001800008cc00301b411c0004e9b00140005d6c0050414e6a005c23500806a1001000061cc00601e823500806a10010000,
0x100086a5071469300646a1001069f0000695001c6a3000469b001469d0018699000c6970020000000002e4ec80030000699000c07338ec00100006a300040722bfc00b08e0000000069f00000472bdc01d]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem w10_u : ¬ FormulaSat w10_f :=
  checkW_sound w10_f (unpack 10 w10_k) 14 w10_p (by decide +kernel)

theorem w10 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282346717447537334593918987812208640) t → 4 ≤ t :=
  lf 340282346717447537334593918987812208640 3 w10_r (by decide +kernel) w10_u

theorem w9 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920938463463374606336534773760) t → 5 ≤ t :=
  e1 (T' := 340282346717447537334593918987812208640) (k := 4) 6 false 0 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) w10

theorem w8 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920938463463374607367326924800) t → 6 ≤ t :=
  e1 (T' := 340282366920938463463374606336534773760) (k := 5) 2 false 32 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) w9

theorem w1 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366683253974979797646827507941376) t → 8 ≤ t :=
  e2 (T0 := 340282365732516021045489804668232007680) (T1 := 340282366920938463463374607367326924800) (k := 6) 1 64 0 24 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w2 w8

def w14_r : List ℕ := [0, 8, 16, 24, 64, 72, 80]

def w14_f : List (List ℕ) := enc2 7 3 (fun r => (340282346717757017621976724692365475840 : ℕ).testBit r) w14_r

def w14_k : List Nat := [
0x353005485e00a8d4000000000000f9a78d5f0f7a70029aad3e0f87a5429948f600a63d9ea7a2894078007a52c9e793c1389a00a50000000000000000a4d21e747793c5e000000000000a35168800a1d0800ac55aa8ee0054aa1df4153a994a270803c2805018040808,
0x2000000000fc0057462bb46000008b45224000000046b8000056c0000000000000ad064000000000b2000000000007d82d74b94421d708642a1000faacadd068218160ae56002dab0815a95568b3592c40000002c2ae000055aaa000000000af402baa87f3f1f40000,
0x373b95c6e00063315884061b098200b7970b6c05fafa0e008300000000000000002d41400008240c0000000017a00b75b6d80000002d6bc000000000815aad368b3d980000b2800000db2406c68e803fdfc00b1001fa12005851a00b057ebc00000002c001f8000000,
0x20000000000c000021800000030e00000000009c342c00000000000000000001854b00214004ae13078200250c093160ad965f2f1740092c0a44000000000000000602fe32485fafaca84df000c900000010800000000000322f600bd0011f79bc00000c7bbddaeb74,
0x315ca800c2000000133940064c00006a800000000001a89800451a600000000028c944c00000000224000005c0000c8e431f118843e1c0086819a40068b419e97673359800108000000c70000000000000000c688c018cc580000000000000000d62b1200000031000,
0x2680000236000019f4c00002748e9cd2800cda48d000ca460046400001c37000000068c000022e89b6004da6b42da00001b244d000000001b801b06421e7c00000006f3d9d6be70019b6b463340021000000031e648398000a72e000045cc400000d80116cb0000000,
0x3b90000000000000001b80000001b7db00001b5da6cf65b1d800001afd700001ad8eeb357aa8e000002a0000000331037800000f80000000a894000000000761e2480000dd00000d40000000742e006a4000016890720000003500000074446900000001cd38001c48,
0x3daeccbe5d2d964ae552994763afd6eaf53a727e949a4a0000000000000000006e511b4d8a15027e48e270c8e4521e8b83a1cfe737f9bcce5f2b93c8e3f1a411f35c780e9ee2f1095c3e17040000e06ff7dbd0000378130102800000c6ec01ba000000000000000000,
0x3edf64f000009db9d48763a9d1cc4b000000000000000000000004ce5727afd4e3f4fa3cf3a9c9cce538389c0de000079bca000000001e4f1800000000788000000000000000000000000000000000000000000000000051cde6d359a4ce6531f0f83bfdeeef73b730,
0x200000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000007dc0000000000000fb000000000003ea000000001f40000001f300003e400004f7e3f0000009800f7fb9dced763ac0034753a400e8,
0x20000000000000000000000000000000000000000000000000000000000000000000003f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc8000000000000000000000000000000000,
0x2000000000000000000000000000000000000000000000000000000009fcf80000fe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f00000fd8000000000000000000000000000000000,
0x1a00000000ff0000000000000000000000000000000000000000000]

def w14_p : List Nat := [
0x40003f4c1ae06d5a5406740003e081ad06bda5406740003dcc1ac06b5a5406740003d8c1ab0471a5406740003d4c11c070a0d306440002c141aa07060d306440001a941a907020d3064400008dc1a606ea0d30644000695019d06a9a5006a4d220645a5306ac006005ce3a0675a550471ea2012411e06ecf520699fba070c23606fda4306c1a4906b1a4b06b9a4506c5a4706c9a4d06cda4f06d1a5706d8000834c191,
0x4699023469703fc69503f869303f54520588af902586a301a86a10019ea2012423300c86a506a4fd306b8fe206bc2370698ff206740007eed8b26288162004c69d021c69702146950210693020c69903b53b2006c238000023500a469f058c69b05886a301a86a10019ea2012423300c86a506a4f5304702370698ff206740007eed8b22be145205881b9695019d0000ff206741b8695019d0000fe206bc1b7695019d,
0x41ae3e081ad2c141aa0001fbb2be811d004c69902dc69703b069503ac69303a93b2006c2380000235007069f079069d078869b07858220618af80098afd033caf70334af50330af3032d8a2058823300c8aff0640afb06386a301a8b0304786a10018b010475ea201246a506a4f5304702370698f6306ae0d30644b0506a8ff206740007eed8b2058803e1a780131a6c08c50cc01d510801e08d000008e411b1a74100,
0x5832061cafa0474af90440af7043caf50438af304358b205886a100186a301a9ea201246a506a4f5304702370698fe206bcf7306b20d306440007eec049004c69f02e069d07b869703b069503ac69303a869903b469b07b53b2006c238000023500e823300e589206358430628afe00986a301a8b0304786a10018b010475ea20124af30434af50438af7043caf90440afd063d8b205886a506a4f5304702370698fd3,
0x4fe206bcf5304700006288697043400008d401e08e401b510c15e4ecc08408cc01408dc1a63f881af3d4c11c00018a21a540ed00002350078239006d44305753b3020c23300502370698fe206bcf530470000628869303b01be7eec04900009eb03ac1bd7eec049000058b03a81bc7eec049000011f01a80131a6c0861a5c0ec1a540eb1a4c0ea1a640ed4ec801b08e000008cc01408d402c1a7c1e51a741e3628c0ce,
0x4580278c11d0010587020058902d458300b92bb010d32b046411c000c1210468585020858100bc57f015c57d015857b015458b03a811f01a80003b28db33968edb046933b044000008d401e08e401b510c1604ecc08708cc01408dc1a63f881af3d4c11c00018a21a7410f0000235008c239006d3d205693b302182370698f7306b0f53047000008c869b043800008d401e08e401b510c15f4ecc08508cc01408dc1a6,
0x414911b800211ac04e480c19548480280010007002411711b40f511a4079119c050119404f118c03b488811e23240bf001c00911c4001000c0620001ea236ccd223688dc35a09672052400211b40a7119c0a611940a5118c0a411a40a346080270020007001404111bc14b11ac0f4001c00911c4001000c0620001ea23488dc35a088c8488811e001058904d058304ac58b03a9fbb0124000048057a15f057e1610586,
0x404000200070014115000c0985988105584c059233800e001c00911c40012344012230c0c023140c1231c0c2232403f23340c40001ea236ccda25a0cd53232814b000846901e046701d446501d046301cd2130100008001c005044c46f01ac46d038046b037d5f202ec8c800388cd016c8c702f88c502f48c30419672052400301888cf03148cb030c007002447100048d100480007a88db33488d323688dc35a08149,
0x4467057c007000c0610024074484c04d000000636cc8c400104650578007000c0610024073484c04c000000636cc8c20010463057400211ac0ee119c0751194074118c07311a40a346080270020007000c11600140d411bc06c11b40e159cc05a58080bc001c00911c4001230c0c023140c1231c0c2232403f0001ea236ccd223509683232c15a000846f03cc46d04e846701d446501d046301cc469028c46b0399213,
0x446505784630574005045566204148ce00388cb05688cd03108c900fc8c703088c503048c303016820524007002447100048d100480007a88db33488d323508da2370c0c0001c003018400904e921305280000018db3233000411b4061001c0030184009039921301380000018db3232800411ac160001c0030660009028d22301e40000018dc3232000411a40a3001c003018400901d521301dc0000018db32318004,
0x4dc20030d430040d23002945200a53d3008d3b3011d8b300582340000b020098239012cafd01c8afb01c4af701c0af501bcaf301b86a00128b0103442330050aff0340af90259ea3005c00700d4ff20674f7306b0f5304702370698b0506aa0d30644fe206bc0003688db334c89e81620eda62880c2009c00801b518302a00007a88d22233c46f0304027002006d460c0a811b800211b406111ac16011a40a3119c15f,
0x4af3032d8a20308edb0468585020857f015c57d015857b0155ea3005c00700d458900ccb0506aa0d30645fbb01240003688db334c89e804845804cec105012c6a001282380000b01042c2350035822002d8120020e4a00d8e3a00692ab053929b00f05820010587020023300c932b026d8b30058eca001458900cc2370698f53047058b03a8ff206740007a88d3227a0121160057a15f057e1610eda628cb0304140c0,
0x4009034c8cb07d08c907cc8cf07d919301d88cd07d48c707c88c507c446200089da04ec46d07f046707e046507dc46f07f446b07e846907e447100048d1004858900cc0007a88d3227a012115ec0cc0098b010390aff038caf903886a20394af3032caf50330af70334afb0338afd033cb0506aa0d30645fbb0124000628cb02032c0262c040e42bfc0e32be40e21a880e52c0c1052bf40cf2bec0ce2bdc0cd2bd40cc,
0x406708c800008d400d60c8019604800839680d938e801a4aec1504a6c0527a8c017001c0353fc819d3dcc1ac3d4c11c08dc1a60000da236ccd320484b031a8423815fc0ce0300dc20030d430040d230029452007d3d300e13b3019c2320000235003583200658120020e5a0364e3a00692bb053d29b0145ea3005c00700d4ff20674f7306b0f53047023706980003688db334c81212c0c6a108e057d033411f230800e,
0x58a3032c0c0370800c350c010348c00a514801f4f4c0384ecc06708c800008d400d60c8019604800839680d938e801a4aec1514a6c03d161000415fc0ce15f40cd08e404b1a8004a162403315ec0cc7a8c017001c035160c081161c0b616040b34cac09b3b280052c080cb3fc819d3dcc1ac3d4c11c08dc1a6162c0ea0000da236ccd3227a01214ce98a32c000cf0300dc20030d430040d230029452007d3d300e13b3,
0x40702bd406f2bcc06e1a8004a2c040d108cc0142bfc0d02be4096628c0cb161c0b6160c081162403315ec0cc7a8c017001c035162c0ea3d4c11c08dc1a62c141aa834c1913f881af0000da236ccd3227a01214ce8035001058503e057f03dc57d03d92aa00d8e4b002d823042cb00033c58102cd32b026ceca0014b02032c58900cc57b0331ea3005c00700d4583020458702d858b03a80003688db334c89e8048533a,
0x4004001c4620008003026046b0738469072c4670720465071967302f561304084710005ea3005c0000018db311b046e354c00823140cb0008467071c465071446b07344690728463047c47100040007a8846c11b8008230c0b6041458100bd33a00d400036ccd3236889e80484035014c580001129a006858502d0e3b002132a06918130034ecb0430234000057f033857d0334b020098239012cafd01c8afb01c4af7,
0x40cd23140cb230c0b611c400123440127a8c017001c0970000d3236cc46c11b8d5323288ce00200980008467057c46505784630574005044c469037846b037d5f202ec47100048c302d9ea3005c007025c00034c8db311b046e00208c423188c90338002119404d118c04c48480280010007000c09811ac1cf11a41cc119c1c959cc0be584c10311c40017a8c017000000636cc46c11b8d5300208c70334028484c04c,
0x4f7306b0f5304702370698b0506aa0d30644fe206bc00034c89e83688db34cec58827889da27709de278046c11b98a2005c002119c0a611940a5118c0a411a407811ac0e64608027484c0400020098233c0c55a0c14b11c40017a8c017001c0970000d323688db311b046e3488d532328098000846902ac46b013846701dc46501344630131193034921200a0004001c0030261673016d61304108cc00388c903388c7,
0x544203f0ff20674f7306b02370698fe206bc000001847011b046e232cdb31a85833025815a5a080c3232809835480304f88069610c02239ac09a5cac031279800f27941095e6809c0468110396c019350c010348c00a60cc02c4f4c0234ecc0473b2c10c08d00002c0802608e404b2bf40722bec0712bdc0702bd406f2bcc06e1a8004a3b680c22c040d108cc0142bfc0d02be40967a8c017001c0973e081ad27ac0eb,
0x42370698b0506aa0d30644fe206bc000160dea211b046e232cdb31a84096000c11b01141210688eca0014e6a00898a2005184200e52ca02b532b015011f01a8fe206bcf8206b4000160cb030470233025c0f4488c11711a8002002000711a40a3119c15f119415e118c15d00140d4370800c350c010514801f4f4c03808c800008d402c23240bb57cc16a230c16b231416c231c16d58080bc000c11659cc05a08e40dd,
0x447100048d100488cf031400301880007a88db3370c46c11b88ca5a0967301cc00211a4078119c0751194074118c073484c0400000db311c046c11b88c223108c611a800901cc15a350c010348c00a4f4c0234ecc04708d000008cc0970474043396c01960cc0962c080262c0413908e40dd51080fc2bfc1382bf40722bec0712be41372bdc0702bd406f2bcc06e4ae802e001c00911c40015a080c33dcc1ac3d4c11c,
0x4db20045442009132b0150d4300413d300e18320064e5a010c11c025d2ba00b8fd306b89eb03acf7306b0fe206bcff20674f8206b5fbb0124000160cb0308cc6a127a0062000846b013846901e44670140465013c46300ed21200a1222010400036ccdc311c046c11b968259c800501d0002119c050119404f118c03b488804111a40de0010007002407311ac0df232000e233405b231c0be23140bd230c106001c009,
0x40713d4c11c08dc1a62c141aa834c191000058327a46a108e0d2301b8002119c1451194144118c1434688192002000711ac16011a40a3001407423240bf59cc073000c0625a0c14b368c01550cc04862480203ae8037232c0965de809011bc13f11b413e279800f276c1272774128277c129278412a278c02a279402b5e280653b28005628801435480304f8802d370800c514801f001c00911c40017a8c00616240b5,
0x458308e171b0480b03047007100388c900fc8cf016568201056120180dc20030d5200c1452007d3e200b51b303bd22300ecff20674f8206b400023404631a848c2232800523108c6233023301c000211ac0ee11a4140119c0a611940a5118c0a4000047011b846c460c06f0020e3a0359813019c11c025c2320000235011d6fa03193b20028b020098b0104e4af701c0af301b8af501bcafd01c8af904dcaff04e0afb,
0x4d5336ccdc323288c223108c6119c03f00388c900fc8cf01648cd016d6820105612018167200a00040579223013d21301351b303c000700248d100480007a88d5336ccdc323288c223108c611940720098b010390aff038cafd07a8afb07a4af90388af707a0af5079caf307986a20394b0506aa0d30645fbb01240002c08026006583300b0e5a067c234000011a000c233025d2ba00b8f7306b0237069811f01a8000,
0x53d300e1452007d44200913e200b4232000023500b18320064e5a010d2ba00b86a30095ea30274b020098fd306b86a506a4f7306b0ff20674fe206bcf8206b4237069a0d30644000160c23827a411d016c00b3928063608c0685c280c74f080182c080263d8c1ab00009e904742331a84d33010400e232403f233c059233405b5a08041584806059c8028001015f488c050484c07746cc0f1001c00923440120001ea2,
0x4071048401a1a7c03e1a6405838ec00850cc01d4f0c021604c00d08d00001a6c10e08cc097047405b7a8c09d4a6c03c4cac0541a8c0252c080263fc819d1a941a93f881af047c06a3f4c1ae3d8c1ab3d4c11c08dc1a6834c191000058308e09e9016c0203ae8037624c0485de809150c801536880c034cc041350c010370800c36c8011348c06e1a800131a6408d1a6c08c1a7c0ba1a7408b1a5c08a1a540891a4c088,
0x53d3008d3c30085813003423400002330189ea3001929b00f12ba00b932b015133a02049db049c9dd04a09df04a49e104a89e9016cfe206bcb02009811f01a9fbb0124fd306b8f7306b0f6306acf5304702370698000160c2381a840170058edb02718b200a579b02554530030dc30300da30054d330060db20044d2301b86a0004d442007869d043c697043469503b469303b18a30014ecb0114d43032011a000d71b,
0x40ec628c0053b2c0450468003048401a1a7c03e1a6405838ec00850cc01d4f0c021604c00d08d00001a6c10e08cc0974a6c03c4cac0541a8c0251a840171a941a92c08026047c06a3f4c1ae3d8c1ab3d4c11c08dc1a6834c191000058308e011c0150011510801e36cc017628c0053b2c04511bc13f11b413e0468003278c12b04740431624152048401a368c015396c019350c01034cc01838ec00850cc01d60cc02c,
0x411b0354e6b03ece3a03e812104f129b00f12ca02b53b2006d3e30370238005c11f01a8f8206b4f530470000160c6a3010c0131a6408d1a6c08c1a7c0ba1a7408b1a5c08a1a540891a4c088514801f51080244f8802d08c800008d402c60c8019396804304700541a840171a8c0254ae802e1a941a93fc819d3f881af3e081ad08dc1a63dcc1ac2c08026834c191000058308e0017004c69d043c697043469503b4693,
0x40037eec04927ac0eb160c017162c0ea047c06a0000e3b047012000b800304740da04841a0046c0d539ac18c396818938e8185610c18b60c8188604810a354c15c350815b34880b92c0004b1a800131a8c0431a7c0b81a740871a6c0861a640b71a5c0851a540841a4c0834f8c0dc4f481a84ec801b08e00174b280ad4ae802e4a6c03c047c06a2c080261a941a93e081ad3dcc1ac3d4c11c0000583005c00304740da,
0x40e123240e0231c1222314121230c120460c0a7001c00923440120001ea20020d2311b404300388cf04048cd05a48cb05a08c9059c8c705988c505955e20448004001c00304448c302d918301bc007002447100048d100480007a88008348c46e11b003c02889e8003c58800109e705d49e505d09e305cc9e105c89df05c49dd05c09db05bc58701ec58500f4581014c57f014857d014457b01e96fa066929a035411a,
0x4ff20674fe206bcf8206b400008cc11c048004300f046d010c0007a88d2311b800800f006d233800e002404023340a1232c06c232406b231c0a0231409f230c09e48480f323440120001ea236cc46f015000e233c06d23340a1232c06c232406b231c0a0231409f230c09e11b803c11b404334880b900241f04ec801b23440127a8c0063d4c11c00006a108e404b04495e30404004001c8ce003800304448cd048c8cb,
0x4004161c07b161403d160405315fc05215f405115ec07a16241ef4a6801a160c017162c0ea0000e3a0024121016c0a227a000f1620004279c0312784094160402f279402b278c02a277c05e277405d276c05c161c0ae161407f15fc07e15f407d15ec07c5ca809a5e6809c4ce80465e280644b28099046800339a802261080393b2800562880143b6801662c80327eec04927ac0eb160c017162c0ea047c06a2c08026,
0x579a019978a019572a01109dd07449db049533b015932b02c52cb01f49eb03adfbb012400039acecb3b6c12004749e815f4071003c9e102509e300a89e700c49e5023c9df03249dd042179a019978a019572a01109db049133b015532b02c12cb01f09eb03adfbb012400039acecb3b6c12004749e815ec06e003c9e707809e5077c9e307789e107749df07709dd076c9db07689eb03adfbb012400004809e8161c062,
0x4ff20674fe206bcf8206b423706980001a853b30100031279800f5ca8044279412f278c1d927841d8277c12e277412d276c12c4b2c07f27ac0eb7eec0490000e6b048011d27a058501d000f2784094278c02a279c031279408f5e680665e280655ca8044277c1d327741d2276c1264cec0574cac0b24b2c07e27ac0eb7eec0490000e6b3b2cedb048011d27a057f01cc00f2784094278c02a279c031279408f277c0c9,
0x40d334cc0184f0c068608800b39280424aa80341600004161407415fc07315f407115ec06e161c06227a40c6162414c5bec0d64a6c19b0470043048405b11ac0f211a407846cc114484c040002003c11bc05438ec0083b680163b2800536c801139a80223548030604c06762c80326288014510802461080394f8802d08c800034880b908d404711c40017a8c00608e404b3d8c1ab2c08026160c017162c0ea3d4c11c,
0x40001a8446e11b046a608c028016967200a08ca00fc004057d21301dc00700240007a888c2354cdb3370c8c4231846700fc05a59c80282328072001015e484c04d001c0090001ea22308d5336ccdc323108c6119404d028c4680008005034846702a846502a446301d8007002447100040007a8846e11b046a370cd322321193019c06f11bc0a811b40a70000470460c054000846d04f446702a846502a446301d9192,
0x4d2300293b301000001a848c23508db2354d1b2001c070232c05a23340c459c80285a0811e001015d488c03b484c04c1188002119c03f119404d11a40ab464c06723240ce231c0cd23140cb34cc018370800c36c801135480304f0c068514801f51080244f8802d08c800008d401c001c009234401208e404b230c0b60024027460c05411c4001348c00a4ecc0407a8c0063d8c1ab3fc819d3f881af3e081ad08dc1a6,
0x404b4aa80344cec02f276c1d427741d5277c1d627841d7230c0b60024027460c05411c4001348c00a4ecc0407a8c0063e081ad2c0802627ac0eb3f881af3fc819d3f4c1ae3dcc1ac3d8c1ab08dc1a6047c06a7eec04900006a10480588160446e11b09e8001c00e232c0bc2334104231c1032314102233c16e23240bf580c0d4584806059cc1960010007000c193001c00923440120024027460c05411c40017a8c006,
0x4fe206bcf6306ac23706980001a841204aac9e936c803f0348004028c8c9037919202ac468000846703c446503c046303bd1b2001cd5200c13e201a58430088e6b026972b00c49e6003c9e500ac9e300a978a0190eca00158a200794430044db30300dc2003145200a4da30054d430040d3300618b3005943300753d3008d3c30084edb0118234000011a000c233010c11d0108e4b002d82300a046b07ec0070024239,
0x40001a84120162058111b846c001c01662c80293b6c046514c00c0468003370c0c00474042368c015350c010392c00b34cc01850cc01d4f4c023608c01c4f0c0217a8c006348c00a4ecc0404aa80344cec02f2c080263fc819d047c06a3f4c1ae3dcc1ac3d8c1ab00006a1048058136cc2350130003046c06404740423b28005392c00b628801e608c01c08d000008cc0245e2c05f510c01108e404b047c06a2c08026,
0x412046cc147001c009234401208e404b0024027460c05411c40017a8c006348c00a4ecc0404aa80343e081ad08dc1a600006a10480588160446d00240203ae8037624c0485de809150c80153688098232c1d011a8028608800b34cc0413928042354803004700434f8802d08c800008d404c36c803f27a000708e404b0024027460c05411c40017a8c006348c00a4ecc0404aa80342c080263f4c1ae3e081ad08dc1a6,
0x40b0161c0af4ca80654c6c0db0470003046c064160c017162c0ea047c06a000012016205803ae8ecb5e28009001c46d002446f009c0001a841201620581001c00e233c0c123340a1232c06c232406b231c0a0231409f230c09e23440127a8c006348c00a4ecc04000006a111bc02700c13e200b4d5301802320000004018423501316130164db200fc8ce00389e804f48cd048c8cb03848c903808c704888c504848c3,
0x570b018cf8206b4b0200982370698fd306b89eb03ac00008e09e804749dc2768e4a4b289e227789e4009c00415fc0f715f40f615ec14d160c017162c0ea0000588160058616112ab00c000415fc12615f412515ec124160c017162c0ea7eec049000012016205801618584276c028003c9e702409e1023977b00dd70b018c9eb03ac0003928eba27689dc27789e227909e80474027001058502d057f02c857d02c457b,
0x457a047023536cc03100105890560585020857f015c57d015933a01185870188581013011a000c12100d4eda00598b200a54530030dc30300d4300413d3008cd2300293b30100d3300613c30084da300554330075ea30018583005c58b03a811f01a8b020098ff20674fd306b8f6306acf7306b00001a8457a047023536cc9e800c4039610c02208c800039ac04408d403a5cac0316248020279800f3ae8027278408e,
0x4f6306acf53047000008d49e427a012100fc03016240ac16140e8161c0e916040e74aa80364a6801a0480003046c09c279402b279c090278408e5e6c0955e280935dec1805c2c17a27a00313b6801662c8029514c00c370c0c07a8c006348c00a4ecc04038ec008604c00d34cc0184f0c021392c00b608c01c350c0104f4c023368c01550cc01d047c06a2c080263fc819d3f4c1ae3dcc1ac3d8c1ab3d4c11c00006a1,
0x58130034d2300293b3010011f01a8b020098fe206bcf6306acf5304700001a8457a047023500c40071600004162415716140b415fc0b215f40b14ca8045161c0620468003048403f27a405f279402b3b28005628801e510c01136cc031160c017162c0ea047c06a2c080263f881af00006a115e811c08d578b00fc030161c07b160405316140e816240334aa80364a6801a38ec008604c00d392c00b608c01c2c08026,
0x400415fc15515f41544c681183aec020624c04850c8015368803515ec0cc34cc0184f0c068608800b39280364aac0307a8c00636c801151080241624033160c017162c0ea2c080263f4c1ae3d8c1ab3f881af00002331a849e80484580161858400cc03016240ac161403d161c0e916040e74aa80364a6801a0480003046c064279c09227840ca5e2c03f3b28005628801e510c01136cc031392c00b38ec008608c01c,
0x40263e081ad00002331a8578a00cc00f2794135277c1322774131276c130278c11d1620004161c06227ac0eb7eec049160c017162c0ea00009e027989e8048057c15f857a161058000d4035368c01534cc01850cc0484f0c0686248020608800b3ae811839280364c6c1564aac0f81610033161c0e916040e727840ca279c09227a409336c801151080243f4c1ae3d8c1ab2c080263f881af00002331a8578a0484033,
0x42331a8411d27a4d4300e000f27a40a2279c1362784133276c05c277405d277c05e278c02a279402b27ac0eb7eec049000178b048058900d80f916200074cec02f00006a1370c120160403503e4588001d33b00bc58000d458501d057b01b857f01cc57d01c411c010c12100cc9e9024c9e702489e10328e6a008984200e4eca00158a20050eda00598b200c8db200454420090dc20031452007cff20674fe206bcb02,
0x404339a802261080393b2800562880143b6801662c8032370800c514801f5e28033160c017162c0ea3fc819d2c080263f881af3e081ad00002331a8412000c80203ae8037624c0485de809150c801536880c0350c03834cc0417a8c00636c80115108024370800c514801f348c00a4ecc0402c080263f4c1ae3fc819d3f881af00002331a8411d27a40380064e5a036183300e171a03213d20040b020098f7306b0000,
0x400416240b5161c08016040b316140e815fc1ec15f41eb15ec13b4cac09b0480032279402b277c05e277405d276c05c5e2803336c80111a800131a6408d3b280051a6c08c1a7c0ba1a7408b1a5c08a1a540891a4c088514801f628801451080244f8802d160c017162c0ea1a941a92c080263fc819d3f881af3e081ad00006a208cc01401d0584001057b01b857f01cc57d01c458701889e900e058900d858100d411c,
0x42370698b02009a0d30644f6306ac00008e06a04f8c01f003c9e902889e704d89e504d49e304d09e104cc9df04c89dd04c49db04c09eb03adfbb01240000480589006800e7a8c1c434880ac1620004161c07b161403d160405315fc05215f405115ec07a4a6801a002405b162c0ea160c0170000e3a048401200388cf01b48cd02848cb01b08c901ac8c702808c5027c8c302788d1004846e00f00000021ea2348c00e,
0x402261080694f8c01f046800304740d65be80c627a004a002000e2c0410a1a8400a4ecc047392c00b608c01c162401a048401238ec008604c00d08d000008cc0141a8c02511c4001160c017162c0ea2c080263e081ad047c06a3d4c11c08dc1a6834c1913d8c1ab00002387a88d2300280131a7408b1a5c08a1a540891a4c0881a6c10e1a640584f0c0211a7c03e50cc01d08d000008cc0141a8c0251a941a93f4c1ae,
0x4f6306ac00008d4edb160402d004c69d040069703fc69503f869303f469b043869901613c3008469f00f94330074234000023300506a300946a506a4fd306b82370698b02009a0d30644f6306ac00008e06a0514c024000846f050846d050446702a846502a446301d9192034cd33031d70b06792aa00d0580001046b03c8469051858501fd1b3045057b01f057d01f4d5205f858702b857f01f972a02692ca0264e6a,
0x40001620580161933b00cc0131a7410f1a5c10d1a540ed1a4c0ec1a6c10e1a640584f0c0211a7c03e50cc01d08d000008cc0141a8c0251a941a93f4c1ae08dc1a62c08026834c1913d8c1ab00002381a818a200c8004161c0ae161407f15fc07e15f407d15ec07c160c017162c0ea000058816012cb00bc003046c04604740424cec02f4aa8034392c00b608c01c048401238ec008604c00d047c06a2c080263d4c11c,
0x40db5c6c0d85c2c0635ca80440470003046c0994b2c02f160402d3b6801662c8029514c02439a802261080694f8c01f392c00b608c01c396c01960cc02c3aec020624c03a162401a048401238ec008604c00d08d000008cc0141a8c025348c00a2c08026047c06a3fc819d3e081ad3d4c11c08dc1a6834c1913f4c1ae3dcc1ac3d8c1ab00002387a886a000d0004161408215ec05515fc05715f4056160c017162c0ea,
0x401c396c01960cc02c3aec020624c03a34cc0184f0c021350c0104f4c023368c01550cc01d1604007162401a048401238ec008604c00d2c080263f881af27ac0eb047c06a3d4c11c3f4c1ae3dcc1ac3d8c1ab00002357a88d221a84edb4ce80190254dc3030179a0198db2017cda30244d430320d33031c9e8009d33b00cd78a0024eca00158a200c858702bc9e3041c9e5023c9df03249dd04209db05ed77b00dd31b,
0x411c08dc1a6834c1913f4c1ae3d8c1ab3dcc1ac00002387a88007036d31a02bc11c00c458600cc57b0154ebb008189300e8581001c58900681210048e3b00218130034b020098f530470fd306b800008d46a14cec02c0014ecb00258a2007978b017d4430044db30300dc202549e8003c9e504249df060c9dd06089db06049e702409e3041c9e1023979a019977b00dd71b036170b018c11c000c11b0118e4b002d823,
0x4000011532b02c011a000c57a00c411d009c9e9017c9e500ac9e300a89df01789dd01749db017178a0024eca00158a200794430044db30300dc2003145200a58b30058edb006533b00b12cb00bc581001cda30054d430040d3300606a000d0d2300293c300853d3008d4330074e4b002d8230070ebb008189300e858900681210048e3b00218130034234000023300506a3009411f01a8b020098fe206bcff20674f53,
0x4003000023300506a300960d30644b02009800008e0000009c11c000c9e500ac9e300a89df01789dd01749db017011b026578a00252cb00bc58100b4eda0058e6a0088eca00158b200a584201a58a200c945300913e3007c6a100189e90275ea2001c58900681210048ebb0080e4b002ce3b002189300e98230071813003423400002370698f530470f6306acfd306b8f8206b4ff20674b02009811f01a800008e0232,
0x400a1a5400b00006a200240b84ec8003000069f00480874ec8003000069d00440864ec8003000069b00400b74ec8003000069900340854ec8003000069700300844ec80030000695002c0834ec80030000693002804b08e000000006a1002411b3fc819d08e0000000145300200dd3f881af08e00000001443001c0dc3e081ad08e000000013e300181a73d8c1ab08e000000013c2001401b3d4c11c08e000000013b2,
0x411c0028e6b00180005cac006036811c0028e6b00180004b2c00b00b81210000e3a000c000047000a006812100000001624009059145300206a200240003b6c0080585443001c6a200240003b2c00703ed3e300186a2002400039ac00605653c200146a20024000392800503e93b2000c6a2002400038e800304f023800006a200240000484000004c6a506a4697003069b0040699003469d00446a1002469f0048693,
0x41771624009161c00c160400b3928005047000a7eec04900009dd004c0304aa80d7161412e5c2c1781624009161c00c160400b3928005047000a7eec04900009df00480925e2c00700009e700440804cac00c0000587003017d5cac00600009e3004017c5cac00600009e100341534b2c00b0000581002c1a53b6c008047000a000179b00201a3047000a3b2c007000178b001c119047000a3b2c007000132b00301a1,
0x49e8000000036cc00705fd72b00189e80000000354c006061179b00209e80000000370c00802749e800000007a8c005003c9eb03ac9e100349dd004c9e300409df00489db00509e700449e5000000027a000000c12aa035c58504bd70b05e458900245870030581002ce4a001411c0029fbb01241210000000279400000a058504b0581002c587003058900241210001fbb0124000276c01400c12aa035c58504b570b,
0x4000000003d4a68000000058500000524a68000000057f000c0514a68000000057d000807a4a68000000057b000419c047000a38e80035bec000000129a000017627a0000348c00100016fb000000e7a8c00500240010000d23000400211ac04e11bc14811b40f511a4079119c050119404f118c03b484819746c8194488819911c400136cc007354c006370c008000000900040017a8c005000047100040935e2c007,
0x4004162c0ea160c017160400b161400015fc003161c00c162400915f400215ec001]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem w14_u : ¬ FormulaSat w14_f :=
  checkW_sound w14_f (unpack 9 w14_k) 14 w14_p (by decide +kernel)

theorem w14 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282346717757017621976724692365475840) t → 4 ≤ t :=
  lf 340282346717757017621976724692365475840 3 w14_r (by decide +kernel) w14_u

theorem w13 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282346717757017622048781186891776000) t → 5 ≤ t :=
  e1 (T' := 340282346717757017621976724692365475840) (k := 4) 5 false 8 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) w14

theorem w12 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282362880302174295109441306606174208) t → 7 ≤ t :=
  e2 (T0 := 340282346717757017622048781186891776000) (T1 := 340282366920938463463374606336534773760) (k := 5) 1 64 0 24 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w13 w9

theorem w11 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366683253975865241362365566418944) t → 8 ≤ t :=
  e1 (T' := 340282362880302174295109441306606174208) (k := 7) 2 false 32 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) w12

theorem w0 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366683253975570093457186213593088) t → 10 ≤ t :=
  e2 (T0 := 340282366683253974979797646827507941376) (T1 := 340282366683253975865241362365566418944) (k := 8) 0 68 0 24 0 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w1 w11

def cw : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.V_meta_104453__k10

theorem PEqualNP.Outside.V_meta_104453__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975570093457186213593088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975570093457186213593088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_104453__k10.cw, by simp [PEqualNP.Outside.V_meta_104453__k10.cw, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩,
    PEqualNP.Outside.V_meta_104453__k10.w0⟩
