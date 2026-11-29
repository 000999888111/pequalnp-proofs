import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_71385__k8

theorem credit_adapted_from_L_meta_9129_L_meta_9349_V_meta_9507__k4_V_meta_9788__k6_V_meta_9830__k5__by_k_sandhu_ilovelisasu_Nico_Habets_Stasana_foudres : True := trivial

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

def tb (T : ℕ) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def pt (r : ℕ) : Fin 6 → Bool := fun i => r.testBit i
def sb (r p : ℕ) (b : Bool) : ℕ := bif b then r ||| 2 ^ p else (r ||| 2 ^ p) - 2 ^ p
theorem ti_pt : ∀ r < 64, PEqualNP.MetaComplexity.tableIndex (pt r) = r := by decide +kernel
theorem pt_ti : ∀ x : Fin 6 → Bool, pt (PEqualNP.MetaComplexity.tableIndex x) = x := by decide +kernel
theorem ti_lt : ∀ x : Fin 6 → Bool, PEqualNP.MetaComplexity.tableIndex x < 64 := by decide +kernel
theorem up_pt : ∀ r < 64, ∀ p : Fin 6, ∀ b : Bool, Function.update (pt r) p b = pt (sb r p b) := by decide +kernel
theorem sb_lt : ∀ r < 64, ∀ p : Fin 6, ∀ b : Bool, sb r p b < 64 := by decide +kernel
def res (T T' : ℕ) (p : ℕ) (b : Bool) : Bool :=
  (List.range 64).all fun r => T'.testBit r == T.testBit (sb r p b)
def dep (T p d : ℕ) : Bool := decide (d < 64) && (T.testBit (sb d p (!d.testBit p)) != T.testBit d)
def vry (T u v : ℕ) : Bool := decide (u < 64) && decide (v < 64) && (T.testBit u != T.testBit v)

theorem res_eq {T T' : ℕ} {p : Fin 6} {b : Bool} (h : res T T' p b = true) :
    (fun x => tb T (Function.update x p b)) = tb T' := by
  funext x
  obtain ⟨r, hr, rfl⟩ : ∃ r, r < 64 ∧ x = pt r := ⟨_, ti_lt x, (pt_ti x).symm⟩
  have h1 := List.all_eq_true.1 h r (List.mem_range.2 hr)
  have h2 : T'.testBit r = T.testBit (sb r p b) := by simpa using h1
  unfold tb
  rw [up_pt r hr, ti_pt _ (sb_lt r hr p b), ti_pt r hr, h2]

theorem dep_ex {T d : ℕ} {p : Fin 6} (h : dep T p d = true) :
    ∃ x : Fin 6 → Bool, tb T (Function.update x p (!x p)) ≠ tb T x := by
  unfold dep at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hne⟩ := h
  refine ⟨pt d, ?_⟩
  have e : (pt d) p = d.testBit p := rfl
  unfold tb
  rw [e, up_pt d hd, ti_pt _ (sb_lt d hd p _), ti_pt d hd]
  simpa using hne

theorem vry_ex {T T' u v : ℕ} {p : Fin 6} {b : Bool} (h : res T T' p b = true) (hv : vry T' u v = true) :
    ∃ x y : Fin 6 → Bool, tb T (Function.update x p b) ≠ tb T (Function.update y p b) := by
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

theorem e1 {T T' k : ℕ} (p : Fin 6) (b : Bool) (d u v : ℕ) (h : res T T' p b = true) (hd : dep T p d = true)
    (hv : vry T' u v = true) (L : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T') t → k ≤ t) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T) t → k + 1 ≤ t := by
  intro t ht
  obtain ⟨s', h1, h2⟩ := q70 5 (tb T) p b t (dep_ex hd) (vry_ex h hv) ht
  have h3 : PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T') s' := by
    rw [← res_eq h]; exact h2
  have := L s' h3
  omega

theorem e2 {T T0 T1 k : ℕ} (p : Fin 6) (d u v u' v' : ℕ) (h0 : res T T0 p false = true)
    (h1 : res T T1 p true = true) (hd : dep T p d = true) (hv : vry T0 u v = true) (hv' : vry T1 u' v' = true)
    (L0 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T0) t → k ≤ t)
    (L1 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T1) t → k ≤ t) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T) t → k + 2 ≤ t := by
  intro t ht
  obtain ⟨b, s', hs, hc⟩ := q141 5 (tb T) p t (dep_ex hd)
    (fun b => by cases b; exacts [vry_ex h0 hv, vry_ex h1 hv']) ht
  cases b
  · have h3 : PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T0) s' := by
      rw [← res_eq h0]; exact hc
    have := L0 s' h3
    omega
  · have h3 : PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T1) s' := by
      rw [← res_eq h1]; exact hc
    have := L1 s' h3
    omega

theorem lf (T s : ℕ) (rows : List ℕ) (hr : rows.all (fun r => decide (r < 64)) = true)
    (hU : ¬ FormulaSat (enc2 6 s (fun r => T.testBit r) rows)) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb T) t → s + 1 ≤ t := by
  intro t h
  by_contra hlt
  obtain ⟨D, hD, hs, he⟩ := h
  have hR : ∀ r ∈ rows, r < 64 := fun r hm => of_decide_eq_true (List.all_eq_true.1 hr r hm)
  have hv := valid_ofCirc 6 s (fun r => T.testBit r) (· ∈ rows) D hD
    (by have h0 : D.gates.length ≤ t := hs; omega) (fun r hm => by
      refine (he (pt r)).trans ?_
      show T.testBit (PEqualNP.MetaComplexity.tableIndex (pt r)) = T.testBit r
      rw [ti_pt r (hR r hm)])
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact hU ⟨val 6 s M, enc2_sat hR hM hnf hlx⟩

def w3_r : List ℕ := [0, 1, 2, 3, 8, 9, 10, 11]

def w3_f : List (List ℕ) := enc2 6 3 (fun r => (17188250249744412296 : ℕ).testBit r) w3_r

def w3_k : List Nat := [
0x112c00000000d7084867836c19d00000001400db041054c2680cf00004fc3300f410d086443000004004280f210b04088c4000000000086c0001ad00000000000000000000000233000034443e00000000000000000b3000041e03d0be85f000017b000000000028e000089806e1150b280002c80000e7000023000011280c84de26e02609b42c604d000000052a057112000000017a0000000000000055000044602d054029c39a0a600000000000000750158444000000000000007300000000000ad03580000000000000000000179000000042805a110824011e1e104703083dc000092000024e12607684941d817e0000a4400000000000000000000a600001c01ca078031400009104a090400023c0c187603ae0f70eb000000000008886f818807409a81942a819700008e85441b90dc08e436e07a0da800046e00007e03ec2a40fa0a883340000000e3864027212d0ca863427a00014006ac4100c70978318000000117800028e00002809e039614a04e03640a404213b85782c01490b1043410600006e82840dc058022842000026013080004c80ca0e000004ce26614109944860cb000097c13a25e03306f41cc00902500bc06c01a0070004026016,
0x100000000000dc00000000c811309f00000ea097000054000016b04f01ec00027a00008581aa000139834c20800013d874400003c05c85a8000000000000042a1300b38000308000000043c0881860000a300000fe0ce00000000d8028828c1482a108281f013424e034019c50804700000001e61aa00003f40e016114180002900da04d896408222b000057c0000000d603240002170e0800039829a00008c8190000000091000004f05e0260000000000000021c00000000cc0000000ec87683e01db0f7800000000000a800000000000000000000000bb0000000017000000000000000000002e8000000006000000000000000001dd0000000000000000004000000013609ac2e226a0000000000025000000000000000000000001e30000000036000000000000000000000000001e800000b0000287000000000000000000000000000ff00004a21c40c0870c2541fd0000a4845220d10600004160000a1800022011407884b82b61960a2056800023b14b8000000100000000000000008901f83f81fb06607e840220000006e82da00000009f400009f13e000046c00013b09d400027413f03500000000b60000000000000000000000003c024c2b20f2,
0x1044021c10c085042009003c023010007c04202200000003be0000f387b40001de00007983d800000007943d60000f207a80001e90000000000000000000000000000005083481a3000068800000010388183262050c9064440813c10184ec2741b4000000000020209b84d831c20a0000000000000000000000000003e850449021e0d986c028024c10e86c835e24a12486c435c21c0c4061c12c095099877018211f00409c839e1f605d85bc11a1f800000001801f50fa07cc00000005c00c402801d00002280be1f7000048c00000000000000000000ba800000000000000000000000b98000000000000000000011e00000000000b70b800000000b605a82d01661210000000164122000000016208c05d02f417c0f6000000007200000000001861a60cd8000000028000000000006202986680000000158000000000030815000019900000000380480aa8000000069000000004e00000000000c003e0000264000000014810c1bc000000000015200000000980e414f000000000002e05f800005405900000000001030bf8000000076077000000000000000000000001480a3c0000f50a58430000000049039437e00008081dc00012c0000a601fe0f8,
0x10c4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003180000000000000000000000000000000000000000000000000000000000000000000000008380000001098000000000000000000000000000000001560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab110075400000000000000001f20f005c8240000094894838c1f90e284a0300000000000000020900000000760b000000000000000000000000000000015415e089]

def w3_p : List Nat := [
0x1003017a0d40ba71082e4f400b804e02dd9fa1772ef85d9c4a0b670e82d5c360b470c82cdc2e0b270a82c5c260b000044042621f0016aa3c3da1340000e1806a12f03084c404a3910f60e3c3d638d0f50e2c3d23890f433ec2eace80f38e54180393003a0e424284a0ba0e5c11919705f84cc17c837045b88817ae1f05e1c2817600602f41a8174e2105c9e8017009c05bb89416ce1d05ab86c168e19059b85c164e15058b84c160000880977c2ec0351c4830470e11f54700b426800009781802620281c8879871e1e51c687907161e367c85cd9d41e22f0078472a0c01c9801d07612042405c872e08c8cb82fc2660be41b822dc440bd70f82f0e140bb003017a0d40ba71082e4f400b804e02ddc4a0b670e82d5c360b470c82cdc2e0b270a82c5c260b000044059fa5de0bb80d471a1e01c5877c7121711c3847d51c02d09a000026201b097817c7221de1c787759ec1dc67685c0bc80081ca8300bda1db1c9801cbd611e41e05bd08e11d1cb8230bde16e8cb82fc2660be41b822dc440bd70f82f0e140bb003017a0d40ba71082e4f400b804e02dcbc61da2f38764bd21d871282d9c3a0b570d82d1c320b370b82c9c2a0b170982c000110167e9780bbc1e1,
0x10be2a3c11e12f06104cc00484c017a0dc00800067e0e442d000009880e026a02d55285ed51e08e097830826600242600bd06e00400033f071e1d200004c4070135016aa942f4a8f04684bc184133001213005e83700200019f838b0e88489c44062000213005e174711018800084a00585c9c44062000212001211d711018800084700705bdc4406200020f0006120711018800083b0028485c4406200020e400c08b711018800083700205ba32e00100017bc01408c8cb800400039701f07de32e00100004cc0041f68cb8004000e2203107d620200c000465c0021f4880803000055702407ce20200c0000bfc0301f2880803000009d00880d472208f1c7823871608d1c687c47121711c3847d51c02d09a00002621f00978308bca1ef2f087b99fa1772ef85d872e08c8cb82fc2660be426048906e08b71102f5c3e0bc38502edc420b91c9801c00c05e3d002e072a0c083502e81380b770982c1c2a0b170b82c9c320b370d82d1c3a0b571282d800110100600d472217c1c785ec71617a1c685e47120721c385e154803854f811d52604254881c472a0c01c9801d07212141d848108e11d426048872e08c8cb82fc2660be41b822dc440bd70f82f0e140bb,
0x10c1897425c25b062801c038267009800c0860008352f412f072138509904c42600c20124aa62062a88814a9a2042ab812220200c0001550a9c54a2a40bec13c1930781548092c62048954440654d101282c18855702444040180003d99550a9c54a2a40be413c09b07c0124aa60f02a884b58c40912a688054160902ab812220200c0001eccaa854e2a515205ea09e04d84dc0322fb0778be41882f504828280ec098009027c2fc2fd0918bdc1d82f30758bc42fa2ff00c02740220005071ed8f6672104d056c0322f70960bf43049f801da8202562f30938bc42fe2fb0930be424a2f50920278024a0e0c082640e854b10015243fe09b03ab1981dc2ff00c027402200062b1ed8f607a73d01c84e341bb0ff283830209903a315c2545550fe953c30054b09495243f80006331ed8f4e7210770124aa61fb2a887e8a9a1f92ab8120000c572aa1538a9454809500645fa12817b87e05e612717885fc13c01204d83b45f612617c84945ea12417f806013a011000283cf6c5542a71528a900980ff00645f60c317c81cc5ea0644ff018c13401204f85f85fa12317b83b05e60eb17885f45fe01804e8044000c565071ed8f4e72104c060400013101c04d405aaa5,
0x12a688299f201663203d0f660762a5863413001204d81e813e03b3da0050f4a0243d080ad9f402767580a19ce029098000025e052133804c97e0302f60020bd60232f38088bbe0212f08080bca01f2f18078bd201d4fc86313f8079505824ca9220912f862c4c218a13186244ca188835801d0780032ab8121090009880803013a011425002d07600541b80102660022f7802a32e0010002a88e1855425e12e896c39317e0bcc26800810800b897207825a84cd7800405e6019c004015002831c9661324b2032800e01c25f80c000106a38e9c44e184bc25d12d84b60080c703cd7960f225c00b800801525a861c966186004882097a07725d824896e0f112f00357a013100380704ce01325f80c04b60c512e84b84c2207001861400106a4bc1c84e3470e3861c284c8262107805400606600283212ea0514b303244b800d12d84c001212f12f831800e01c133804c00106a4bc9c84e3e71d3871c304c8262130084402a003028001418e977027a59019400038f9c304b600800304c001a25b0650974192967064259418e00400a802425e25f06325e0308003021801c03826700980020d4bd03909c38e1870a13209884c0131027258c0ca00800a897801a005,
0x117882b405a13402a2a3c426837002465c0020003d017b472a0ab024954c1e0551096953432a55702400018c65542a71528a90101009026c1f009904b027c07654f09d952c27454909ca7fc0e69f909c02740231010060000f667a73d015505f219f065953826ec56031826802409904b027c07654b09b152426a9ff03227e432809d008c4040180003d99e9cf4055417a867832609f01d953c32454b0c895243209f90c7c4040180003d015505f60d1009026c1ee09904b027c076a0807b27fc2689f909602740220003d81e9cf402f7035804813207604d81e8f640163d2809013e12767c00a99d60282a5884826000025c00b825e05325a825496609455080c44b800d38e88444b613038f00d954421000484bc97a07725d824896e0f14bc083d7a013113286204c618913086284be18b505824d3f807900380704ce01325f80c20d60072f60020bd602309a83d554820e2f38088bbe0212f08080bca01f2f18078bd201d04e804509000941d80142660022f7802a32e00142600bc00072138d1c38e1870a2aa0e4c5f82f30ab80b897220d25a825496609412e00344b618e38800b1528026676803cf4e07462b832ce380312a7012554002a2a98830aa220b,
0x13d39e90f447a03880bc013c09b0d201f58ac0632aa067d3fe0730001eccf4e7a03880be413622703eb1580c65540cf27fc0c80003d99e9cf4071017a826c44c07d62b018caa80d14ff830c0007a73d01c405f609b0d0000025e05209881c554603654801a8e3e0fd386031c26a0104b203292ee04f099800909400b41c8018000bce1c9896c00a144006898c13825f032a58812e26503e2eec1a04bc01712ec19e4b703492cc19c4b90ce92d433825d022098413625b020af340f6bcf0cda5a413497504c801002a0030669c7c44a71d1121c684467111111c3844270a110002443eaa30cd2a84332a9e0cc2a540d0a9204c2a3805a00700e099c0264bf01841ac00e84a005a12001284700720f000683b002a0dc0080001c984d402006512f00352c409713285004c613f5dd88784ce01300041a8e164bb13009704b4008002833c01a26510e898c43825f10d899c02600083512dc4c025c12d00200d202e25c886897a13e25d865c96e21925a88609662175df08597940fc0001c6ce1e4be00183340322fb07d8be41f42f507c8bcc1d62f70760bfc03000050727ec5f82f006a804813613d04f88541322144ff06593f40cc4fc84f013a0110001e98f467a1,
0x12f4807507600541b801026600241e000cbde00a8cb80040007b73d99ec0f4e7a238d1c40726098082811413206c3d3003cf680143d90058f6c0323d8805cf4a0243d18068f4202b67600999f402767c00a99f803867b806d9d602867480959ce029098000025e1a554a80b154203155180d954a03c3888100e3a06738f8140e360fc390810c00401500285112ee04f00380720d60072f60020bd602309a8040bce0222ef8084bc20202f2807cbc601e2f4807578207f5e584f979a09f5e783597a207741e000d09400b424002509802f423803907600541c801906e0040998008bde00a8cb80040004bd1c9896c0101a6009026c20609f01da7e81989f909e0bc045209d0088000f6e7b33d81e9cf487a23d01c68e2009802280481361a404f81f813a0110001edcf667b03d39e90f447a038d1c405e009811483545fa18250784093f40d450404ac0007b73d81e88e342f004f81f820254b0a1953c1965551141524284c6208031580e8c6407a0000f6a7b33d39c7813206c02495542825530d1954434454d0d08bf00322f91138bd444c2fb0d0153c1fe2f303c952c13c549069b1841fc9fd03d315413ac530690bdc0d655702444040182ff00c0000f667b0,
0x125e8e4c4c4260098802045604504c81b0f680143d90058f4c00f67d009d9f002a676009954603655080c552a02c38f8140e3a06638888a92d20574ba83612ee1463d080ad9ce0293d180699d20253d280919d602838d815953e0473d8805d9ee01b2f60020bd602309a8040bce0222ef8084bc20202f2807cbc601e2f4807509400b42400250780032f7802a32e001423803907600541c801906e0040001edc72625f098800c35010504c81b0f4601a6748094f6201767b806ce360fc3db00c99f80383da0050f4c00f3d900599f402767600999f002a098000025e1a555180d952a02c55080c554a03c38f835ce2204038e8198e42043001005400a1454ba814400e01c835801cbd80082f5808c26a0102f38088bbe0212f08080bca01f2f18078bd201d5e081fd79613e5e6827d79e0d65e881dd072006423803909802f425002d07800342400242660022f7802a32e00100012f472625d004069c00012f02984c4084aa1018aa480aa71d0821c38190135008259819297502884cc004848004a0ec00a0005e60e4c4ba0050a28114f4a0243d080ad9d602867380a426000009780f552a02c2f60020bd602309a8040bce0222ef8084bc20202f2807cbc601e,
0x13d28090f4601a3d080ad9d802667b806d53e04767580a19d202567380a426000009780f552a02c38884192e41484b481b400e01c835801cbd80082f5808c26a0102f38088bbe0212f08080bca01f2f18078bd201d5e081fd79a09f5e783597a2077425002d09000942600bd078003423803907600541c801906e0040998008bde00a8cb80040004bd1c9898401022c00a801428e0030200001780968388802000c10600a801428e0030201c40058a9401e84b8000131115a5a40ae25e006801c03826700984d4020bc103f89940f906b003896c34c25d0d3a0f0006133001000097a393131098001022d02282640d87b400a1ec802c7a6007b3e804ecf801533b004caa301b2a84062a950161c7c1fa71d0821c4428e00400a800c3507b601933f0070aa501e1c843087b100b9c6c0ac7a50121e8c0347a10159c2c0b2cf700daa7c08eceb01433a404ace7014aa3c0b000700e17b00105eb01184d40205e7011177c0425e1010179403e5e300f17a403abc103faf3413ebcf06b2f440ee96902ba5d41b09770a325e418c25e006897434e26503e096c34c267009c1ac00e84a005a12001283c001a13005e84700720ec00a83900320dc0085ef005465c002000,
0x100285340d80980229ed80647b400a1ec802ccfc01c33e804ecf80152a94078aa301b2a840627210c19c7c1fa71d082001002a0031179e9801e7b100b9c6c0ac7a50121e8c0347a1015b3b004ccf700daa7c08eceb01433a404ace701484c000012f01eaa5405871108325e435497711725d4292969050098845a2611162f440eebcf06b2f3413ebc103f801c03906b00397b00105eb01184d40205e7011177c0425e1010179403e5e300f17a403a84c017a128016848004a0f000684700720ec00a83900320dc00813300117bc015197000800097a39300400e40d80980229ed00287b200b1ed8064cfa013b3e0054cfc01c2a8c06caa1018aa9407871f0281c740cc7210219e84056ce70149e8c034ce90129e94048ceb0141c6c0aca9f0239ec402ecf700d9e9801ecec01304c000012f01eaa540585ec00417ac046135008179c0445df01097840405e500f978c03c5e900ea128016848004a13005e5ef005465c00283c00184cc00484700720ec00a83900320dc0080005e825d92e87101c9800c45e06c04c0114f680143d90058f6c03267d009d9f002a67e00e154603655080c554a03c38f835ce3a067390810c00401500286a4f4c00f3d8805ce36056,
0x103a31901e8a0c0a528280ec9fe04b44040182ff00c0000f6a7b33d3826406600d13286c84c61b113086c04be18725a00b896623325d842497207825b842978010612e81104b610700380704ce01325f80c000106a4b41c4497800805080344ca1af13186b84c21ad12f86184ce01312d841c4ba04400041a92d04b311980b896a1ac25988c977e1ab5de88c4e1e05538681a952604254881c497e030835801c96e10a25c81e097610941d80150720060002f04978393098801446e06c04c0114f680143d900599f402767c00a8f6c03255180d954203167e00e0e3e0fd38e841154a03c4bb85192ea0d839084c44bc00d13285004c613f5e8824979e1085e6836897402e25b81a49720f313085217960f24b986a4f4c00f3d8805ce360563d28090e1e0553d18068e1a06a3d080ace1605967600999ee01b54f811d9d602854981099d202554881c59ce029547816026000025a820096623012e81104b610709780f57820d94b4826952a02c133804c97e030835801cbd80082f5808c26a0102f38088bbe0212f08080bca01f2f18078bd201d25e80e509400b424002509802f41e000d08e00e41d801507200641b80102660022f7802a32e0010001c40726008,
0x112e82504b6132133804c4be05713081b44c60a0132837000106a4b492cc0101ba00c8bf41be2f10da0bec1f62f907d0bdc2a22f507c8bcc2a0a0b085a7f029e9fa06a02781bc0990199e8c034ce90a71ed00287b200b1e9801e7a50121c70132a9003533e80c2cf803033b00beceb06ea5d008270c09804b8000a9202a896801a71e0cd84c446e70e0d5897412abce0ce2f00100bbe0d6001c03826700997b00105eb01184d40205e7011177c0425e1010179403e5e300f17a403a25f02b89840da26305009941b89680509c4029a4bd01cc1ac00e2ff00c20e400c84a005a12001283c001a0ec00a13300117bc015197000800096a393004001447c14c17981e4a9609e17e88d85e20cc2aa88d4a920d34fe81e98aa09d4fd840d8a60d204d004813a0110001eccf4e7a43d11c3413c09806f01905e80194ff018c5ee1b317d86485f213b62b832ca9c23488080305fe0180001eccf4e5542a515205f82f2178027813614c09a27f80c62f600cb15c2542f509b8bec3262f907c0bfc0300003d99e9caa854e2a515205f82f217802781362340a08bf0032554080952c28654f06595242842f10a58bcc12609f06d8bec1862f90398bdc2682f50323188200c56,
0x102ba5a01427100a692f407306b003a0e400c847007213005e84a005a12001283c00184cc0045ef005465c00200025d0e4c01000512084058c40912a5863541609317908f05e20cc2a4834c5fa23b17b83d8aaa23a2a783fd3f610362983494120f763083f8134012880803013a0110001eccf607a73d11c6c13c09802d00645f619117c84e85ea1362a505305fe01888080300007b33d39550a902fc17b0bc85e009e04d88f00322fb0c80be42722f509a95202982f10aa8bdc1ec2fd11c8bcc0f25550dc952c13ca0907ba7f40f4c5504e826802409f0371e94048ceb06eaa480aa70e064259819306b0039c700f6bcc0409ec402ecf70aa02640667b400a33e80c27b200b33e00c07a6007b3b00be12e00004c408ea9e02b1c681e4bca07997b00105eb01184d40205e7011177c0425e1010179403e5e300f17a403a2ff00c440401809d008a0ec00a5ef005465c00283c00184cc004847007212001284a005800097239312e801447e019179854c5fa0df17d86e05f21b717b88e05ea1b617886d13fe0db505842d3f814f17f80600007b33d39e90e3a09f03700344b614412e851579e1b55e685484ce013835801c0004b71c989904c426012f001447a00d,
0x12f60020bd602309a8040bce0222ef8084bc20202f2807cbc601e2f4807509802f425002cbde00a8cb8004266002424002507800342380390720060002f38e2039312e802048803304c0414f6c0323da0050f4c00f67e00e19f4027676009954a03c55180d952a02c390810ce3e0d738881017a20925e7842178210938d81bd2e610c3d180699d20253d8805d9ee01b3d900599f002a098000025e05355080c4e3a0664ba8144bd80082f5808c26a0102f38088bbe0212f08080bca01f2f18078bd201d42600bd09400b41e000cbde00a8cb8005090009099800908e00e41c80180004bb1c98974006156006896c28825d0a2af3c210bcd06d12e848226506e098c140261036897c0ae9680509c4029a267009c1ac00e4bd01c800072600800281281aa2fd06f8bc44809fa06a283c204a0b08582780b47a300d33a429ca900351c3031c25a006897447e0990199ec402e7b60191ed00287b200b1e9801ecf70aa33f0184cfa030b3e00c0cec02f84b8000131023aa780ac71c03d9c681e4bcc040af281e64b8017099c0264bf01817b00105eb01184d40205e7011177c0425e1010179403e5e300f17a403a4b511f12cc3744b711e89941b826305009840da25f,
0x10000e4c4ba00807005545e00192aa81f45e609317e86f45f60c317c81cc5ea06462b01d14140764ff025813024539004397a015825c00b896e1b55e709105ee06b3d3003d9d802654a80b097e03025e80e52f012e259825096a09538584352c61bc386890d2ca24238d81bd2e610c3d080ad9ce0293d180699d202538781555260423d8805d9ee01b3d900599f002a098000025e05355080c4e3a0664ba8144bd80082f5808c26a0102f38088bbe0212f08080bca01f2f18078bd201d25d8558004015002812800e01c835801c5fe01841e000cbde00a8cb8005090009099800908e00e41d801507200641b80100007101c9897401024600c8bc42aa2f30ab8be433e2f50cf0bec1a22fd094027802455503e826c0eac560ddb1981dc7b7082c1ac00e2f70358bfc03009d0088000f667b03d39e88f4072138d1c40e1c70c3850e4c4ba09812280c8f6e10567e00e013203355280f0f68014390810d9f40275e883c554603625b00b8e3e0d725c867497e03025e80e496609425a8254e3606f4b98430f4601a6748094f6201767b806cf6401667c00a89761563d3003d9d802654a80b0260000097814d54203138e81992ea051001005400a04a00380720d6007,
0x101712ec27e4b912592d43624b30d709884944b703492fc06000083512f04c025e12e09680100e302282640667b60191ed00287a60079ec802c7b100b9e940487a300d1e84056cfc01c33e804ecec01333e0054cf700db3ac050ce9012b39c052aa501e2a8c06caa101884c00007210219c7c1ae71d0339c6c1f812f01eaf44124bcf0842f341b4bcb0cbaa540584ba0171c441424b912492dc4904b50d812cc35a96903692fc0605ec00417ac046135008179c0445df01097840405e500f978c03c5e900e92f407200200a801409400700e41ac00e84c017a12801683c001a12001284700720ec00a83900320dc00813300117bc0151970008000726261004038805c4bb0a012e448e4b50d912cc35e26400692dc0d226700992fc06000083512f04c426012f09704b400812500c99f80383db86a026000009780f554a03c54a80b0e4218538882852f20c64b4815cbd80082f5808c26a0102f38088bbe0212f08080bca01f2f18078bd201d25e80e4004015002812800e01c835801d09802f09980090780032f7802a32e0010000e4c4be00807080b897207825b8429780040388091897615625a825496609425f80c097a039001005400a04a00380720d6007,
0x113083884be0e112e838097a039001005400a04a00380720d60072f60020bd602309a8040bce0222ef8084bc20202f2807cbc601e2f480745fe0182f7802a32e00141b8010266002425002d08e00e41e000d07200600012e472609900409380322f90398bd40c89fe031b15c2542fd06f955421e54f0ad15242b22f303c952c13c2fb0d0282c37cc6307227f40f4c5504e826802409f03f0bc40b62f70358bfc03009d0088000f6e7b23d81e9cf487a23d01c74e3471004c093002409b081827c0769fa06627e427809d0088000f447a017882600b604504c80cc0007b73da9eccf607a73d21e88f4071a388070408a0990199ed80647b200b1e9801ecfc01c33e0054cec0132a94078aa1018aa540587210219c740ce7110202f441e2bcd0a92f0421471b037a5cc1047a1015b39c0527a300d33a404a7a501233ac0507b100bb3dc0367b400a33e804e13000004bc0a4aa301b1c7c0a097702789681c6261071097c1c225d07012f407200200a801409400700e41ac00e5ec00417ac046135008179c0445df01097840405e500f978c03c5e900ea13005e848004a0f00065ef005465c00284a00584cc00484700720ec00a83900320dc00800025b8e4c01025a,
0x10770bdc0d62ff00c02740220003db1ec0f4e7a03909c445e009812900645e615717c87145ea1c417d83445fa12804f0048aaa07d04d81d4aa21c32a687098ac1bb63303b8f6e24f178816c13224e17b81acf4c00f676009952a02c3900438e3824d38881017a01585e602057820784ba01052f00c538584352c60e538787012ce1bf38d81bd2e60823d080ad9ce02938681a95220713d180699d20253d280919d60283d8805d9ee01b3da00519f4027098000025e05255180d8e3e0504bb813c4b40e313083884be0e112e838097a039001005400a04a00380720d60072f60020bd602309a8040bce0222ef8084bc20202f2807cbc601e2f480745fe01804e80450780032f7802a32e001425002c266002423803907600541c801906e00400012e472600812d8930f661c10001edcf6a7b03d39e90f447a038e9c68e20098127855c5e4019178852caaa07d17e86f45f60c317c81cc5ea06450605298ac0744ff0258e1610d4b18394e1e1c04b386fce3606f4b98208e1a06a54881c4f6801467d009ce4010e5e805612f00c517b81acf4c00f676009952a02c38881017820783d8805d9ee01b3d080ad9ce029098000025e05255180d8e3e0504bb813c4b40e3,
0x100409700322fb0778be41882f50482828122c6308995503902fd07315241a654f07f952c13cc5306931841fcc5504e826802409f03f1ed84ac2f30e38bdc2b82f102d8bfc03009d0088000f667b03d21e88f4072138e1c68e2270a04c09640322f907c0bd426e2fb0688bf41cc2ff00c0000f667a02aa1538a9454817b0bc85e009e04d87200925550a0954c3465510d1153434255702444040180002a71528a902fd04f039802409b09e827c0769fe08827e438c2fc00c8be44aa2f512a0bec4a67a71290bdc2b809d0088bfc0300003db1eccf607a03909c44e142f217802604ac01204d81e813e03b4fe01e53f218c04e80440007a43d00bcc1301c7009026c1ee09f01da8201ec9f909602740220003d81e805ee0980ae04458ae1122aa03e013415b04f80eca9e13b2a584e8a9213950784953f213888080300007b63d99e98f407213888be44aa1012a78600aaa11163102458ce07562b844813415b2a584d8a92135507849141609088080300007b63d99e98e4271117a8950224c5608882682b6554068a83c24c0003db1eccf4c7a03909c445f625300c8bf42202f30a98bec4a22f90e28bd43889ff06d827802409b03a954c4a05510e19534384c66,
0x15e6836978210925d00b896a25c25c896c96e25a3da0050f620173d28090f4601a3d080ad9f402767b806d9d602867480959ce029098000025e05255180d8e3e05038d81bc9661324bb813d2e608212d038c4c20e212f83844ba0e0001005400a04a25e80e400e01c25f80c20d60072f60020bd602309a8040bce0222ef8084bc20202f2807cbc601e2f4807509802f4240025078003425002d08e00e41d801507200641b80102660022f7802a32e0010000e4c010070024953c3662f600c95242842f10a59554226553078154425a54d0ca952c28609f0858bf43922fb0778be41882f50480bcc126c6407a2830294c6208028280ec09812c9ec802ccf80152a840627200871c740ce71012c2f404aebcd099af00100968083a5e018a70b086a58c1ca71b037a5cc1047a1015b39c0527a300d33a404a7a501233ac0507b100bb3dc0367b400a33e804e13000004bc0a4aa301b1c7c0a097702789681c6261071097c1c225d07012f407200200a801409400700e41ac00e5ec00417ac046135008179c0445df01097840405e500f978c03c5e900e955c0911010060bfc03084800497bc015197000a128016133001211c01c83b002a0e400c837002000096a393,
0x102f9ed0028cfa0309ec802ccf803004b800013102c2a380b270a027258c1d000803817b00105eb01184d40205e7011177c0425e1010179403e5e300f17a403a83b00297bc015197000a12001213300120dc00884a005a0f00060003d81e887262631310090f4806e675837413c05a5490154e3404638705792e615d4b3897ce380a404c80ccf4c00f676017cf6801467d0184f6401667c018025c000098816151c05938501392c60e800401c0bd80082f5808c26a0102f38088bbe0212f08080bca01f2f18078bd201d41d8014bde00a8cb8005090009099800906e004425002d0780030001ec0f44393132898401a26512f098c13825f0328974378267009c1ac00e261073896c0829750511c7014800803800012c63930740138e160594b1839551e05812d003426000013287284c614912f83604ba051097814d2e80a355080c44ce013835801c26a01000401c04c20e741b8010266002424002400071c1c9829000012f02984c40b0aa1018aa380b271d0511c2809c97404da58c4ba13500800200e0133001212001283700200007262610738704f6c0323d90058f4c00f67e00e19f002a676009954a03c55080c552a02c390810ce3a06738881017a2092,
0x113285744c615f12f85852e404638d815953e15467b005cf602683d180699d214e54801a8e181cb4b2899c4ba0444b48580e2002c54a00f425c000098816151c05938501392c60e812d81052ea0a238e02904c20e700401c0bd80082f5808c26a010133804cbd201d2f38088bca01f2f18078bc20202ef80860d6007423803907200641e000c26600241b8010bde00a8cb800400039301a00344ca26613189944be264133804e0d6007130839c4b60414ba8288e380a412e81112d216038800b152803d09700002620585470164e1404e4b183a026a01000401c1078003099800906e00400025947262670121e900dcceb06e82780b4a9202a9c6808c70e0af25cc2c2967131897801a26313109944c2267009c1ac00e261073896c0829750511c701480990199e9801ecec02f9ed0028cfa0309ec802ccf803017b00105eb011979c0445df01097840405e500f978c03c5e900e89740889690b01c40058a9401e84b800013102c2a380b270a027258c1d013500800200e083b002a0f000613300120dc0085ef005465c002848004a1280160003d81e887262680121e900dcceb06e82780b4a9202a9c6808c70e0af25cc2be9671301c701480990199e9801ecec,
0x103702640667b400a1e9801ecfa013b3b004caa308a2a5414e39001a8e3c4e038b1379ec802c7b100b9e940483890391e8c034cf801533dc036ceb0142a4c084ce90128e540a81300000e1c09838d025aa8406e84a005a0f000639701f0e4c068848004a11c01c83b002a0e400d19700084cc00400038e9c6cbda13409704580b409f03702640667b400a1e9801ecfa013b3b004caa30b22a5414c7a300d33a404a7a501233ac0507b100bb3dc03684a005a0f000684700720ec00a8390030000f6671d38d97b471e131138016813e06e04c80ccf680143d3003d9f4027676009954616354a8294f4601a6748094f4a02467580a0f6201767b806d09400b41e000d08e00e41d80150720060001ecce3a71b2f68e2c26226f01a8e342f23870bc2a7c08ea910388e540a813000004d43323911370e3c4da38b1360e242c439701f0e4c06884700720e400d19700084cc00484800480015425ed09700dc0a85ec0040e5006a5df0ba8e1c39a5e10b98e242c45e9135979c4d45e50b8178c4d21350340e4414e38f0530e3439838b052b3e80c2aa202933e00c0aa0029b3b00bea9401ec65c0025ef0050e5c07c39301a20f000684a005a1200120002f504bc22a00d,
0x117e848d8c60e450783b413401204c83a85e20ad3db8594f4e0a93d203a4f440ac04f82a954a0f554a81a152409854802a0f661173d002ac26811655080dc25e1152f60020bd60ae2f48220bce0872f28218bc60852f08210bbe0831c980d013a01142600bd07800341d80150720062f7802a32e00100041a8e4271d38d8e544fc0e617e0064a9627d2a789f0a9227b17d83ec5f20fa17b85445ea0f917985418a427a62a09e53f41d017f80600007a53d18bc013c0990750020bd20882f3821cbca0862f18214bc20842ef820c72803a2f689e0bd611e38e028ce34046835004d2ea2774b989d8bde00a8cb800620200c000099c01205c00c8bec1f62f907d0bdc2a22f507c8bcc2a09fa0e8026002409b0e78bc415a7a20561e8015609f0551edc2ca7b308b9e9c15239401a8e4411e38f0470e2c11a389060aa941eaa950342a40150a8e01684d022c38d0258e1c098aa101b8bf439c12f08a97ac23c2ff00c027402239701f0e4c06884c017a0f000683900320dc0080008359c74e365ed13c0124aa62752a889d0a9a27362909c8a961292a78568a921594fd83558ce075631839141e0ed17e8738aaa2712ab812000106b3db1ec8f462f004d873c0b409f,
0x141e000d07600541c801a32e0012f7802800106a3888e543a61673900598e380a338d01192f20c64ba83612e616183582244ce05c000097c0121180578bf41be555087a82c37cc6307202680240990750bc415a7a70549e901d27a20561ecc22e09f0552a540d0a9204c2a40150aa101b9e8015613402a04bc22a5ec00417ac15c5e9044179c10e5e5043178c10a5e1042177c1063941401c7014671a02325d40a297308641ac11226702e0e4c06809d008a0f000683b002a0e400d19700097bc01400012e80242360351c8823c71e08e1c582347120c154700b471a04b1c3813026811655080dc25e03f2f600e872e03e1c980d106e004880803000071d38d8e505001673900598e380a338d01192f21aa4ba85252e615f83582244ce05c000098c0121190b39c802cc71c0519c6808c97913fa5d43949730aec1ac11226702e00004ca00908d00d472208f1c7823871608d1c4830551c02d1c6812c70e04c09a045954203709780fcbd803a1ca89fa20200c41b80107260341cb80f800106a3909c74e3616701a8e1c39a3890b10e4414e38f0530e3439838b052aa880a4aa0029aa5007a39701f0e4c06884a005a12001283c001800072812f01f82bcaaa10f,
0x13d18068f4202b67c00a99ee01b67580a152604267480959ce029098000026a02d547813471a04b1c3813154203709780fcbd803a1ca874ce362833880a08e181cb4b905212d206d4b28a060d6089133817109400b41e000c72e03e1c980d1090009423803907600541c801906e004099800a20200c000098401211c03f02781bc2f102d82640667b400a1e9801e7b601933e804ecec01333f03a4aa30b22a5414c7a1015b39c0527a300d33a404a7a501233ac0507b100bb3dc03684a005a0f000684700720ec00a83900320dc0080003d99c68e1a5ed1c784c450a07e04f03785e205b04c80ccf680143d3003cf6c03267d009d9d802667e074554616354a8294f4202b67380a4f4601a6748094f4a02467580a0f6201767b806d09400b41e000d08e00e41d801507200641b80100007b338d1c34bda38b0988a1006a3910478e3c11c38b0468e241823870260e34096aa101b84bc07e5ec01d0e5c07c39301a44040180005478e5009a0af17e8440aaa1114ff84f58ae11204d00481320ea17882b4f4e0a93d203a4f440ac04f82a952a06854902615200a83d002ac2680542f60020bd60ae2f48220bce0872f28218bc60852f08210bbe0831c980d013a011,
0x13d180699d20253d900599f002a55080dc5ee15c04c8a1cf6201767b806cf4202b67380a426000009a80b551e04d09780fcbd803a880803106e004099800908e00e42400250720060001e9c72800914502bcaaa11317e87258c410050501da0d608938e82892e80412f58a199ce02938501392c60e512d00344c211c12e846c4ca11a13184644be1181338170f6401667c00a826000009a80b551e04d55080dc25e03f2f600e87260348808031090009099800906e0040000e5013200914380645f61d717c87585ea1d5179854c5e219617e875141012b4ff836c5fe0180001ec0f4e2f604f80245100d517e87513f40d450784085e205b04f01681320333da0050f4c00f3db00c99f402767600999f8168551845152a0a738d01192e608212d00344c211c12e846c4ca11a13184644be1181338170f4202b67380a4f4601a6748094f6201767b806cf6401667c00a826000009a80b551e04d55080dc25e03f2f600e909400b41e000e20200c424002426600241b801108e00e41c80180003941c8802451207e04f03785e205b04c80ccf680143d3003cf6c03267d009d9d802667e05a154611454a829c7200351c78a147162843d90058f620173d28090712072,
0x103da5d413200400a800c19a70e0b61c282d6c540b531402d29fd0db27e432800700e099c0264bf01800241140008351e94f4271c38d9c40aaa2f504d8a4c01a26304e097c0ca96204b89940f8bbb06812f005c4bb06792dc0d24b504009740884b904092cc19c26104d896c082bc106ca5a4134bcd03da5d413200400a800c19a70e0b61c282d6c540b531402d29fd0dc27e431e00700e099c0264bf01800241140008351e94f4271c38d9c40aaa2fb04d8a4815e5551488bf4520c65147a83451c09a00902641d42f10569ed451a7a70549e901d27a2056027c154aa30cd2a540d0a9204c2a401507a005584d00a85ec00417ac15c5e9044179c10e5e5043178c10a5e1042177c1063941461c78516977027896801a26108e097c23025d08d898c23226508d41ac11226702e0e4c06809d008a12801683c001a0ec00a839003465c0025ef005000001208a01a8e3c14c38b052aa5004cced0079e9c5143911448e240e4a9302104c000038d0258e1c098135016aa8406ea8f02684bc07e5ec01d0e5c07c39301a20f000683b00284cc00483700244040180001ca002451828804f0168e340464b982084b400d13084704ba11b13284684c611912f84604ce05c,
0x10538e3c14c38b0528e240e4a940132a4c0841300000e3409638702604d405aaa101bb3b401ea8f02684bc07e5ec01d0e5453039701f0e4c06883c001a0ec00a13300120dc0091010060000f4c16d00c8bec3ae2f90eb0bd43aaa0814bb18452c71b14a9c7421e5540578bf41cc7110e9952c25254f0ad15242b22f70760bcc1d706b0e7b19c0eac63072283c1da09a00902641d42f10569edc2ca7b014a1e901d27a20561ecc22e09f0552a941eaa9e0cc2a48130a900542a8406e7a005584d00a812f08a97b00105eb05717a41105e7043979410c5e304297841085df0418bfc03039301a027402284c017a11c01c83b002a0e400d19700097bc0140003d30e5453000d13182704be0654b1025c4ca07c5dd834097802e25d833c96e06925a82004ba04425c82049660ce130826c4b60415e083652d209a5e681ed2ea09900200540060cd38705b0e1416b62a05a98a01694fe86dd3f213817c00645ea29317d8a4800e01c133804c97e03000482285fe01800041a8f4a7a138e1c6ce2055517e0bd85e42f004d8a5401a26304e097c0ca96204b89940f8bbb06812f005c4bb06792dc0d24b504009740884b904092cc19c26104d896c082bc106ca5a4134bcd,
0x10000e500ba0351c8845071e1641c5858c70e04c1c6812d5420372f600e8712072549810826000009a80b551e04d09780fc72e03e1c980d1076005099800906e0048808030000aa31ca0a7805c4b903c12f413e4bb06d12dc2a44b5099af00080bcc033800802a005063a59019425a00689745384b30dd09941b826305009840da25f02ba5a053671c089b188122a0b14d1c3c3725540e40bf41cc4bf018099c026549069953c1fe54b04f41ac0bcc5306931841fc7100d2315413a00714c82680242f30e39c341bc2f102d9e8c034ce90129e94048ceb0141ec802ccf80152a8406e2f70359ec402ecf700d9e84056ce701484c0000135016aa3c09a12f01f97b00740090451e982da09d008c40401883700204cc004847007212001283b002a0e400c0001ca027813029f00a800c0cc00506425d40a2966064802411400038e9c384ba00614e01fd78010625e02860d605e004822800096838880185360351c885a071e1d21c5874470e04c1c6812d5420372f600e8712072549810826000009a80b551e04d09780fc72e03e1c980d1076005099800906e0048808030000cfc1ca0a740322fb0778be41882f50480bfc0300005058bf05ec2f21780a6806a391,
0x40a839402ec65c0025ec15584d455400015601a107800354a0aa40001351550020bde00a2f58aa0bc62a72f28a98bc22a52ef8a90bce2a32f48a880005ec15582a4f4c16d1ca0174000a9415482ba32e0011ca01740005eb154022232e0011ca01740005e9151021e32e0011ca01740005e7151821a32e0011ca01740005e5153021632e0011ca01740005e3153821232e0011ca01740005e1152820e32e0011ca01740005df15200344c609c12f81952c409713281f17760d025e00b896e06925d833c96a08012e811097208125983384c209b12d81057820d94b4826979a07b4ba8264008015001833497e030133804ce221103870a84e141c683581785f80d50038a8141e10238d01f93f814f4fc00ed3f40d438e81b93fe0db04f0a7c5e205b04c80ccf6801467d009d54629e3db00c99f829d3d90058f620173d28090f4601a3d080ad9f002a67b806d9d602867480959ce029098000026a02d55080dd51e04d09780fcbd803a0048228f4c16d425002d090009423803907600541c801906e004099800a20200c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem w3_u : ¬ FormulaSat w3_f :=
  checkW_sound w3_f (unpack 13 w3_k) 13 w3_p (by decide +kernel)

theorem w3 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb 17188250249744412296) t → 4 ≤ t :=
  lf 17188250249744412296 3 w3_r (by decide +kernel) w3_u

theorem w2 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb 16755898088346413192) t → 5 ≤ t :=
  e1 (T' := 17188250249744412296) (k := 4) 2 true 9 3 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) w3

def w5_r : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

def w5_f : List (List ℕ) := enc2 6 3 (fun r => (16782920098433788136 : ℕ).testBit r) w5_r

def w5_k : List Nat := [
0x104e88f40001900c7863800000011b800048023f11f03e44620f800007883c21e012a077c3bc0000000000000233000000000022010f88782a425210e8000000000000000000000000005503c800000008840000000bd000009406509c04dc26c00000000000000ce000000003a1fc0f987c00000000dd80002f200008680843f61f20f7800037800000000002f002c108800000000009a8000000000066800040610a0fd07c43dc1bd00000000000000bb80c82e00000000000000134000000000015c01c028c000000000000000013300000003fa0200b504c426012f09404a82580000f5000027e13e09e84f027613a00000000000e70ec075c23200006d80003d600007307683b210c05a80000000000f402d01660b2038053829a0000b300000e80eb07502700c805200000003d2111087843844c05811280004040000ba84402e81ff0ff01c400000007a84242101070a780002ca00005d82e81720b706f8378000000000000000000004b800000000000007b41c600000000000000000a20000000000000000000021700000000000000000000000145000000000000000000000000e1000072828414111c86482460d600c80a80d4012018801001a030,
0x100000000000780b2000024821508d000046005010383d00000c804c01b800000000005b820c00008981781260000000860000049044831c1d200000000002ec07310986583920f703186342800000000600000251000000000023607100002fe00000003d83d80000c4073443200000000004a61cc000077400000010b000000000000000004640000000000000000128050c000151000000000000000000001c000000000000000b8046054c000000000087000000000002780001040cc06643341b00d88000000000013800020600000000000000000d500002d801f0000280000000000000034800000000b400010200000000000000cf000000000010300b8000204000000000019d0000000000037102830400000000000000001a3000000004c16b04f800000000000000000001a900000f00001010000000000000000000000000003e03c80ba05c02d800000000000005f41360af069047400000008f000022a09a06984803120000c18000000075063000000000012780000000000b3800018610b0b408bc0000000000264192000000000000000000000000c20ca126000000000000000000000bc08905b44b625a07703b41d8000009805002a191,
0x10b105842c015f0af0000000000000000000000000000000001a10d406bc0000000d0069c35c0000cf869835a0000d286b00001ab00000000000000000000000000000056c2b41590ac055c2ac15502981540a8048023811849624a0e287103861970e1070438009606e837030c24e0000000000000000000000000007f03f41f81480a385183cc1e50eb07543a81e30e987483a21d00e787380000000c3867012219b012009438e1b804584940d21ba00000001201b70db06d400000004400a400602f00000000ae1b900004c8000000000000000000009580000000000000000000000094800000000000000000000d50000000000087093000000008604282101060d800000001040d90000000102068045023411c04100000000d600000000003660a906600000000360000000000092020028800000001d8000000000026810c000117000000008a03f03300000000a60000000180000000000007406c000031000000001e80f815400000000000f400000000d408407b0000000000034047800008803905400000000da000000037c17c000000027200000000000000600bd84600000d104a02f82de000028845800000008e01c800006d00003140be06f,
0x85cc2e423c0ca86300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c44761940c580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d064c31400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023e122000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200108079c0000000b480000000000d9049c1ae00005283a01e00ef0a6052c2940000000000000000000000020a0f100000000000000000000000000000012c184163]

def w5_p : List Nat := [
0x17108224f4008804e021cbc21b02f186bd9ea12d2ef84b1c4a08670e8215c3608470c820dc2e08270a8205c26080000440426a1b3019aa3c2561340018e180d212f04884c40683910d70e3c35a38d0d60e2c3563890d533cc352ce80d40e54120393011a0e41b08420950e5c0d119704784cc11c837033b88811ae1f0461c2811600602b41a8114e210449e8011009c043b89410ce1d042b86c108e19041b85c104e15040b84c100000880977c2580691c484a470e0d654700cc268003097813026203c1c8869c71e1a61c686947161a4678868d9d41a22f0068472a0901c9808d0760d742004a072e0688cb823c26608e41b819dc4408d70f8230e1408b003015a0d408a7108224f4008804e021dc4a08670e8215c3608470c820dc2e08270a8205c2608000044059ea5de09681a47161271c4849870e0d654700cc268003098811025e0391c8868071e19f1c686799dc19d6768670bc40d51ca8240bda19b1c9808cbd619a41e049507e0d41cb81a0bde1248cb823c26608e41b819dc4408d70f8230e1408b003015a0d408a7108224f4008804e021cbca1992f38660bd21977128219c3a08570d8211c3208370b8209c2a081709820000110167a9780bbc1a1,
0x1099802907e00d41e005506e0070000e2c3e6003097810826203d09a80cd5321bb54904cd51e129099802908000441d803906e0070000e243e800309780fc26204109a80cd5361ba54804c951e12b099802908400541c802506e0070000e1c3ea131711013400084400d84a9c4404d000210800a12871101340008400020351c4404d00020fc01a125711013400083c00a835dc4404d00020ec01c0d87110134000839004819dc4404d00020dc00e1248cb809c0005ef0ae01a232e0270000e5c3ec1b98cb809c00013300506e232e027000388809a1b7880800400119701386da202001000155c02e1b588080040002ff00806d220200100002740160691c884dc71e1361c684d47161341c484cc70e13254e01a952e03e54980f5522041098000c26a1b309786c99ea12d2ef84b072e0688cb823c26608e42204c507e0d441d835d0720d841b819dc4408d70f8230e1408b71082247260230030158f400881ca82420d408a04e021dc2608070a8205c2e08270c820dc3608470e8215c4a08600044040020691c884c071e12f1c684b87161b11c4849870e0d654700cc72a0901c9808c72e0688cb823c26608e41b819dc4408d70f8230e1408b003015a0d408a,
0x100287204be0b612e83784b60dd00380b84ce00200184fc00106a5e425c0e3270a0e5071caa605c2a8816ca9e05a62f02d4aaa02417e871800106b3d79eb4f567a83d21e881780182a6811ca960462a481145f401117c81645ee04e17a84ec5e613a17884e540e1c517f80422020012ab805c0007af3d69eacf487a22aa1548aa054e17e071c03054d0e2152c3865490e1155c02f1010008000aa85522a815385f205900c153438254b0e0152437e55700bc4040020002aa1548aa054e17b813803054d04a952c1b854906d8bd00222f304a0bc40b009f06c8bec27c2f909e8bdc27855700bc4040022ff008000140e7af3d69eacf487a22aa1548aa054e17e0714018099038826c0daa0305a27f00ae09d0058000f567a4179827812800c04c824c13609250283693f407004e802c0007ad3d10bc413c0580380bc00222f302b8bd40dea0103727f40da9fb049026801809f06c8bec27c2f909e8bdc278a060df02642702ff008027401600062f1ebcf507a43d10bf016a01117d82cc5f20b217b82c540006c04f00301361bd17a84ec5e613a17884e413213817f804013a00b000317940c7af3d40bf037c00309880f825e06b09a80cd52c13454a86f151e127,
0x117c83a85ee0e917a826d3fc04f04c00305e609417881605fe01004e802c0007ad3d59e9cf487a217e0be813c09a0a400a496e14725a851896614513200c04c601d13080684be0b612e83784b60dd4b8806497a01225d804c9720145e40058e2c09a38a0264e260743878260e1a06038582ed8b805f62d01418b205e62a825d8a605d62883a013400c04c813c13e0e750283994060e54ff81cc4ce00225f80a013a00b00041a8f5a7ab3d41e9cf487a23d01c64aaa55217d853c0524b70ea92d43a84b30e992fc0504b900a12ec0264bd00900020d4bc913180740524b70e912d43a24b30e812fc0504b900a12ec0264bd00900020d4bc913080680524b70e792d439c4b30e6897806025d072096c1c6009039099417426305c8984170007017099c0044bf01400020d497138c9c5ce2a70e38612f09744b800c80bc0061cc00285092da0e24b30510000715387097401000607200bc0060e1002837d2de0964b20380000717386096c01000607183804b403012e85104be1434b5872d2ce1424b2837c00802f00481c84ca0ba13182e44c20b84b8072800613f00380b84ce00200041a97907193891c38e1870a00b00c04ca1c913185044c21404b102dc01002f,
0x14b1850497e02800041a8e164b625a12c84c600800283e80524bd0a992ec3c6bba0a912e43c49630a012fc0500008351c2c96c4b4259098401000507c80a496e15125e87849761e025c877c96a1de259877577c1505e1077000071338792f80060be079097c16c97100c9c50132c5a028280c0c271604d31700bea0503a899405426300e89840344bd00912ec0264b900a2f2002c2f50379c4c0e870f04c1c340c0a0103731640bcc5504bb14c0ba09a0a40bcc1282f102c027c3b670b05db1443b42fb0a79c601e255302e15440b654f02d15501e0c5e05a899c00506b05e0000f5e7ad3d59ea0f4e7a43d11e80bd439217e03fc0222f90ec8bdc3b02ff00800014062fc17d0bd05e42f003080c04ba0de12d837400097013309904c426012f03c80222f90eb8bdc3ac2ff008000140a2fc17d0bd05e42f003a80a496e14725a851896614525f80a097201425d804c97a01200041a979226501500445ea14e17985345e214c17c83bc5ee0ee4fc012140006c17f80400007a83d01540a9c2fc17d027c3b601117c83bc5ee0ee17a852c5e614a178852413c14804d83a0a9a0ed2a583b0a920eb17f8040000c513d69eacf4e7a43d11e80aa054e17e0be83b4011,
0x13d080ed9e403567800e99d80bf67a01a99de04467580f19d2034673810c26000309781ac26a03354e84d95361f254c87c552a1f054784bd0840054200011078015422006d07e00d41d803907200941b801c26600a00017b472438f0fc003d2e201913280a84c601d130806897a01225d804c9720145e40058e3010338b0408e2809f3898404e1e0c03868278e161002f503fc5fa0fe133800a0d60bc3d60098f5401e3d300b4f5c09d3d480b0f4a0363d18094f4203b67900d59e003a67602fd9e806a67781119d603c67480d19ce043098000c25e06b09a80cd53a13554d87bd5321ee54a87b551e12e421001508000441e005508801b41f803507600e41c802506e00709980280005ed1c90e343ee0b612f03c800097013309904c426000780a497a0fd25d83f09720fb13203c84c60fa13083e496a09c25b83e09660f712f87b17920f64b8818978a0f54b687ac00802f00182f8e2a1ea38c87a4e1c1e838503d0e241e750182f540e0d94fe03cd3f004850001b00121e604f0568aa80182a98564aa21582a7855ca9a1562a58554a9215400380b84ce00225f80a22020012ab805c00106a3d79eacf507a43d00bf41fc15325e00a577415225d87949721e4,
0x10af97842bc5df0ae8e502085ef0ae465c04f1010008000bd80000088bd43fc2f30fe8bfc0200004fd8bf05f42f817b0bc014004a2f6035426a0332f58304bd21622f38584bca1602f1857cbc215e2ef857551e1fc41b801cbde15c8cb809c0007a01ca832805acec01c97b020812e0018e542b613102084d4080a9001baa7009283c00ac40400213300520e401284400d8000f4c7a238c9c3472624c007a5c4032265015098c03a26100d12f40244bb00992e4028bc800b1c602067160811c5013e7130809c3c18070d04f1c2c2005ea07f8bf41fc26700141ac1787ac0131ea803c7a60169eb813a7a90161e9406c7a30129e84076cf201ab3c0074cec05fb3d00d4cef02233ac078ce901a339c08613000184bc0d6135019aa7426ea9b0fdaa643f4a950fcaa3c2603900348e3c3f038d0fb97b0208842002a10000883c00aa11003683f006a0ec01c839004a0dc00e1330050e5c3ec3870fa8e243e838b0f9c4040020001ca0e4801000f4b880644ca02a13180744c201a25e804897601325c805179001638c040ce2c10238a027ce261013878300e1a09e3858400bd40ff17e83f84ce00283582f0f580263d50078f4c02d3d70274f5202c3d280d8f46025,
0x1052aa48186a9003c8e480103950258bf414855505197b000084000220f002a83b00720e401200009a827c14c06117e88045f60e717a852c5e614a178852540416e4fd85b4aa616c2a683b4a960ec2a483acf5616b3d105a98a00bb678827d9d009e38a8430e180a238505a4bd416854c828552007954700cc2682001c9002072a04b2f6000108000441c802506e007000155413e0a30088bec1ce2f90778bdc1dc2f5085954c184551085153c2cea0305e8bf42cac560b31ea803c710084b3c0098a9403584b8006131021b3980767a002427e40f02f30318bc40a29ff03b9e980ec3920040e540962ff00817b000084000220f002a13300520dc00e0002aa84d013e20000184c407012f035aa3803ea950849c281e87110b28bf00222fb0840be420e2f70830bd429c2f10288bcc0c613300520dc00e83c00a8bfc0200004ff27e472613403c02805fa0f417885913f41054fc0120f460253d080ece1601f67480d19ce04354780e026000309780e45f607317c83a85ee0e967680b53fc1631c9002072a04b2f6000107200941b801c26600a41e00540007a609a027c0ec04a09a87fcbd80008cb809c00039504f812c1aa5eb06097a42c45e70b097942c05e3,
0x1835808c5e2051179818ce2802054c0108e2c01c54d00fce3006454e02a0e1601f547829c5ea10b50182f4f5401e6780130e1e03154982a59d40363d203cd3fa207097000c26204367300ecf400484fc81e13fe0773d301d826a0a61c9002072a04b41f8034bd800017f804026600a41b801d07600e420001108801b421001400070c17d027c41200f4b880644c201a25e804897601325c805179001638980ad52e06567700b0f5006c13285c44c617050082c45fa0a42aa828c4ce002835808ce2802054c0108e2c01c54d00fce3006454e02a0e1601f547829c25c003098810d9cc03b3d001213f20784ff81dcf4c07609a82987240081ca812d07e00d2f6000106e007099802908801b42100150800040001c38e182f704f88200222f90870bdc21a2fd05215541462f10288bcc0c62f5085a80c17a7aa00f33c009812e00184c4086ce601d9e800909f903c27fc0ee7a603b0e4801039502584d414c2ff00817b000084000204cc01483700380013fa2fa04f881c1362f40308bec1ca2f302b8bc40e09fe0b1a8082dc9fd10327ec2da7a71029eac2d67a41021e882d4ced101b3c413ecea06033a013c7150861c4440470e0b79c301445ea0b42a64142a95,
0x1039a0dc00e5ec000027c00c09d005a0f002a55700bc4040020003d08e4c5f612f10600ad52e06538903159dc02c62c03114020b32aa0060aa20542a58118a920452a7814caa60522a6811c13400c04c813cf4c02d67600e53fe07341f8034bd800004f801813a00b41e0054aae01788080040007a91c98bec25e20b007a5c4032265015098c03a26100d12f40244bb00992e4028bc800b1c4c05670f0189c3406ea97032aa4c152a9103d33b8058cea01b33a004a7a80361e901e67a2082a8041669fd08827ec2e82fa1051c2c03e7180321c580387140102a3c14ea9c0542a6807ea9802104b8006131021b3980767a002427e40f09ff03b9e980ec135053099c00506b0118e48010395025a0fc01a83b00720e40125ec00020dc00e84400da10800a84000204cc01400004f80181402f90878bdc2e69fa0829e8c04ace903d2a4006e70c1048bf41485550518bc40a212e00184c4086ce601d9e800909f903c27fc0ee7a603b0e4801039502584d414c5ec00020e401213300520dc00e00017d027c41400f4b880644c601d130806897a01225d804c9720145e40058e2602b54b81959dc02c3d401b04ca17250082c85f001117b88205fa0a42aa828c4ce002,
0x1064955003055102a152c08c549022953c0a6553029153408e13503caa441445ec000210800a09d005827c00c84000220fc01a83900484cc01455700bc40400283b00720dc00e00038c9c307262fb10700999e40353d6817d53601c62e8268e2e01938a02658b405004d0030132071501839540a0e625c805097601325e80492e000f13080684c601d13380084ca02a5e40058e1e03154980f4e2602b54b80f8e1601f54780e0260003097844d8a60c909a81e55220a28358090aa80182a88150a960462a48114a9e0532a98148a9a0472f6000108400504e802c13e0062ab805e20200141b801d072009099802907e00d41d80380007ab38c9c307262fb10680c4e1c0c854982a58a80c767500d8f4814f3d08830f5220b3d1844813400c04c813ce300643d60098f5401e3d300b55380a867902459e004c67600e53f61744fe84413fe0738358090aa80182a88150a960462a48114a9e0532a98148a9a04741d8038bd800004e802c13e006422006d08400542000110780152ab805e20200100031487262fb097844c03e70a088aa3c14ec5006333980769f9084155003055102a152c08c549022953c0a6553029153408e09a006026409e7a6016b3b00729ff,
0x10279e8c04a7a6016b3a40f4cec01c84b80061350202a7009271805504c4082a9001bb1480c070c108a7fc0e706b012155003055102a152c08c549022953c0a6553029153408e09d005827c00c5ec00020e401283c00a84cc01484400d955c02f10100080007262fc17d884c0524bd07e92ec1f84b907d899001e26307d09841f24b504e12dc1f04b307baf241ec9710312f141ea004017800c17c7150861c4842070e0b79c282d2009107aa64142a9608b2a48186a8e01984d000612f0542a740c8007017099c0044bf014210000883f006a0ec01c83700384cc01484400d80020d47181c984c015409d67a01a8f5e0b554e81918be0f138c8838f5202c3d280d8f4602567781119d603c67480d0260003097844c26a07954882898a60c92aa0060aa20542a58118a920452a7814caa60522a6811cbd8000422006d07e00d41d80390720090998028aae017880800413e0060001c307262fc17d884404c7ad049b3c806a0980062a6c03809b08a9c5c032c5a08a1c50040a9801d33c403c7ab106a5c001e265015098c03a26100d12f40244bb00992e4028bc800b28141cc26700141ac04870b00faa3c07070f018aa4c07a713015aa5c07c13000184bc226c53,
0x100208640222f90838bdc20c2fb0108bc40a22f3031a7fc2327a70662a5414a2f508c281422e09a00602640647ad066aa6c1961340250bfc02084200297b0001197013827c00c09d005a0f002a0004fc8e545f81810500be420e2f70830bc42c89fa10ba7e02ea2fb0109e801947a20adaa400f213402520e40125ec000465c04e0001ca8bf0132032018096c12c25d071097c42c96e0bfa5b02fc96810a802005e005031099417426305c89841709700be800c17c71903d9c5c2f87120629c442cc70e0641c2822271508a317c2f6c5d0bd3160188c5710a315018ec50063316c22a7af0bc9eb419a7ab0bc1ea02ee7a70661e902ec09a0062a74080a9b065aa64142a9608b2a5414aa9206182642ea1340251e801943940040e4c4264bf014099c00400701741ac04855400c154c0a455102a153c0a654d023952c08c549022a8041669fd08827e421009d005827c00c84400da10800a84000220fc01a83c00aa0ec01d19701397b000055700bc40400200017e0bec04202925e83f49760fc25c83ec4c800f13183e84c20f925a827096e0f825983dd7920f65e283d400802f004884800e02e133800897e02800041a92e071838a1c2c00417d006026c0ba099,
0x138c15545f80ab05a9ea40587a501b1e8c04a7ae04eb3bc088ceb01e33a4068cf403504c0154a9d03217b000083f006a0ec01c839004a1100360008353178e3039317e01f001809b06327e43020990191e8019409d005827c00c0006280e545f82580bea5c444471508a316c22a0031109c28222c500631eac2f009a0062a641429f90c082640641340251e801943940040e4c3004bf01441ac04809d005827c00c840002465c04e5ec0000000e3070f2aa8bf044602925a888097a21f25d887897221d25b854496621c5dd086d77c1500001c3ce164be0018884434005031099417426305c89841703940040e4c30106b01200012e271838a1c3caaa2fc11100f552403109802a907600e00041a8e3070f1c986000222f90590bdc162a00062316418a71310c9c5c2f82f508c0bcc0c62f1028b1742f4a0508ba7fc23209a00602640647ad0669ea02ee7a70662a6c196a9608b2a5414a1340250bec04306b0120bfc02009d005827c00c842002a0fc01a83c00ac65c04e5ec0000000e2870f2aa8e545f8264131098000821a018096c12c25f0a189741c496e0bfa5ac43096c0bf002005e00305f001c05c26700112fc0500008351c58e2871338789904c4260,
0x12f600005fe010421001508000400015545f82f817b0bc025e09b114003d2e201913280a84c601d130806897a01225d804c9720145e40058e160ad38681818a605d3d1833ce2607462c8178f520ce50085353f60a017900445f210e17b84345ea22517888913f80c762a8320e1e03138b0070e2802054982a553403f54c010825c00309880f19d403617d80844ce002835809026a04054e01247240081ca82b18bc07b38c02ac5fe01041d8039084005420001026600a2f6000108801b0001e94aaa2fc04d8468076ce70539e801d0a8e00fb1401765ec00020dc00e000385955472612f04d82b406e70c064aa440f4c5208933a004a83900497b00000004fd1e8caaa393097826c19e02b389031552e06562c03119dc02c41f8034bd80000002800f525551c984bc1360ce0bd9ebc2f209a0062a7408009901904d009409d005827c00c84400dc65c04e5ec00000018be39517e02b00222f90870bdc21a2f508c0bcc0c62f1028a7f018ea0508ba7fc2327ad0669e9c1987a40bb0268018a9b065aa5414aa9206182640641340250e5001039303e315419070f111b17c1e22fb010c1ac0482ff008027401609f003210800a83c00aa0ec01d19701397b0000000,
0x1015098c03a26100d12f40244bb00992e4028bc800b1c3406e71303a2a440f4c5902f33a004a7a90671e880b0a010a60bc04502f91138bdc44c7ac0131c580387140101c2c15acf2048aa6807ea98021099c00506b0120e4801039505631780f67180559c3c130c5504b9e9423483900497b000009f003210800a8400020000aaa2fc097826c45200f4b880644ca02a13180744c201a25e804897601325c805179001638981d0e1a06062c81798a605d3d48338f460cf50082c93f610f133800a0d602438582b4e2802054c0108e2c01c54d00fd084005420001000071938715547262f9097826c44e00f4b880644ca02a13180744c201a25e804897601325c805179001638981d0e1a06062c81798a605d3d48338f460cf50082c53f6173133800a0d602438582b4e2802054c0108e2c01c54d00fd084005420001000071938715547262f7097826c44c00f4b880644ca02a13180744c201a25e804897601325c805179001638980ad52e06538681819dc02c6298174f5006e3d1833d40006f4fd82805e801117d80844ce00283580905e60574fe81b4e1e09862a825cf4a11a38582b4e2802054c0108e2c01c54d00fc7240081ca82b18bc07b38c02ad07e00d,
0x100f1e9805acf2048b3c0098cec01c84b8006131116826001809b11604d4080a9c0248e4801039505631780f67180558bec0425ec000210800a84000220f002a133005027401609f00321100360002aa8bf004402667900d4f5a0d054d80718ba09a38b8064e2822b4b8003c4ca02a13180744c201a25e804897601325c805179001638980ace1e03138680dce1601f54b80f952603d548810551e038133800a0d60242f6000108400541f803507600e41c802506e0070001c64aaa393098826445a01e67800e8f5611b54c80818b60992f600010800040001c50aaa393098826445601e67800e8f5605054c80818b609938a8064e2c22a501818540a0754b8003c5ea06f13280a84c601d130806897a01225d804c97201417881c140206e5e400593f60923d480b0e2602b3d18094e1a037385807d9de04454b80f99d2034548810551e038098000c25e22938782605e605762a825d3fa06d3d284685f6021133800a0d602409a81015380491c9002072a0ac62f01ece300ab2f6000108000441f803507200941b801c26600a422006c00055517e026c45802667900d4f5a05f54d80718ba09a2f600010840050002810e2c5551c984c413622a007a5c4032265,
0x108f152c30a2f203a8bd430825d0721c50040a9801d33c403c7ab0c1954c15c551068953c23854908e8bc40b0c5c06828101262fb010955404400701712fc0507a3012b3a40684b900a12ec0264bd00900240e4970007899405426300e899c00426100d2f2002c70f018aa4c07a70b00faa3c07070d01baa44082713015aa5c07c13003e84bc15f06b0118e4801039501920f002a5ec000155c02f101000827c00c84000220fc01a839004a0dc00e83b0070000f5a71917e02644660182a68254a960dc2a48474a9e11c2a88344aa60ae2ab805e20200104f8018000c5d2aa0bd43080182a68254a9618217a01845e609462d046d40407117d8084aaa0223d280d99d603c1788160f4602567480d026007d09782bc7240081ca80c8a9211d2a78470aa20d12a982b98b80d02ab805e20200104f8018bd800041c802507600e0001eb4f562fc04c860c080a9c02484d000671805541ac04684400d84cc0140001c984c025c07d03a8bc41b42f305a0bd4136a04049a8080e29fe0279eb004c7aa00f1e9805acf2048b3c0098cec01c8bec0425ec000210800a84000220f002a00017e04bc1320af03a8bc41b42f305a0bd4136a04049a8080e29fe0279eb004c7aa,
0x10078000e3071738512f84cc264131098000c24301492dc3204b504e12f431e4bb0c712e431a4b311b2f24318bc611a80012e271838b92f8006237017800c1c200905b9c5803800503125bc12c9630912a6806a9700078968060cf301309943162630c5098431225f09089742407ad02c1554044007017099c00506b0119c2c03ea8f01c1e8c04ace901a04c00fa12f0578e480103950191c6416084200297b000009f00320e401283700380005f82f104c834c06025f09089742402f00308bd44682f304a3168236a020389ea803ccf001d2a6404025b0719c5403271600e2a6806acf30131eb446600903925c001e265015098c03a26100d12f40244bb00992e4028bc800b0bec042555011001c05c26700141ac04670b00faa3c07070d01baa4408270f018aa4c07a7a501b33ac078713015aa5c07c13003e84bc15e3920040e5406409f00317b0000840002210800a83f006a0ec01c839004a0dc00e00038c8bf01320b000c153412a54906d952c30454f0c4154423e553069155c02f101000827c00c00062d95505ea23411912d8052bc011892d4460710084af1030ea9405f800805eced01680141be7a711792cc30c964070315c45c25a018153003025f,
0x1835815800e19517f8040bd800041f803507600e41c802413e00604e802c0007181c98bf048a03012e86444b61224b102dc01002f0018910e2802012f847953003a17900459e201e17a8610f5618362e0340f5802667900d553601c0028188e2e2434b8003c4ca24213189044c2240178834c5f205917b8138aa605c2a8816ca9e05a62f01f0e320b0385807d51e03809801f425e0af25f80a04ce00200380ba0d60231c9002072a03217d8084aaa02242000105fe0102f6000108400541b801c0002fc04c81540524bd11f92ec47c4b911e92dc3204b504e12cc478bc40c3af243180004b89c60e2a4be00189100222f511d8bcc3282fb0108bdc09c2f902c954c0b855102d953c0b4c5e03e1c6416106b0118e4801039501915540442f10698bfc02000017e09941322420088bd44742f30c98bec0422f70270be40b255302e15440b654f02d31780f871905841ac0463920040e540645550110bc41a62ff00800005f826304c89040222f511c8bcc3242fb0108bdc09c2f902c954c0b855102d953c0b4c5e03e1c6416106b0118e4801039501915540442f10698bfc02000017e0984132240018097c47025d0c8896c24496205b802005e00311b80140c4970,
0x1099802a20200104f801908801b04e802c00106a50228085f82f71240064e2c01c38a008153403554c00e99e60266788078f5a05f3d581418ba0ae62d8348aa404e2a889192e000f130806897a01225d804c9720145e40058e2602b38780c4e1a037385807d52e03e54980f552204154780e013400c04c8154e3007e133800872407f2a786584c617013285c4aaa02242100150800042f6000107e00d41d803907200941b801c13e006880800413a00b00041a9408a0217e0bdc26224700c9c580387140102a6806aa9801d33cc04ccf100f1eb40be7ab02831741a2c5b08f826801809902a92e40284bb00992f4024bc800b1c4c056a9701f1c3c062a9301e9c2c03ea8f01c1c3406ea910208e480fe71803f210800a84000217b0000839004a0dc00e83b00720fc01a09f003027401600083528114049712a88bf026224606097a81e0394004155404519701380020d439217e01fc1825ea0780e50010393122c1ac0ac0070ca95540451970138000e302fc03f00445ea06f179815c5e207050081b93fa06d4fd82485f205917b8138f5202c3d280d8f460252a98170aa205b2a781699de04467580f19d203462f01f02600aa17d8084aaa02204d0030132055,
0x12a58614a9224d50182d13f80572aa808813400c04c815400e02e133800897e02809a81015380491c901fce3007e41f8034bd80002ab805d07600e4210015080004099802a20200104f801908801b04e802c00106a17e0bcc4aa0182a98308aa210a2a7859d8ac1233d300b59d8039097000c26204467700b0f5006e2a68254a960dc2a4836d40006f4ff826caaa02204d00301320552ab805cbd800041e005426600a41f803620200104f801813a00b0000bf05ea13412a003d2e201913180744c201a25e804897601325c805179001638b0070e2802038980ace1e031385807d53403554c00e952e03e54980f551e03809801f425e03967980999e201e38689319da02d3d6817cf560503d3848cf4611262e82b98b60d262b83098a624b2a901644ca1722a88928a9e2494ff83a93f610f17c00445ee248501818540a07517d8084aaa02204d003013205538c01f84ce0021c901fd084005420001107e00d41d803906e00741e0054bd8000880800413e00617f804013a00b00041a85f82f41790bc04ac04e2a98308aa210a62b048cf4c02d67600e425c003098891ca9e1964ff83a4aaa02204d003013205509a81015380491c901fce3007e2f60001078015,
0x8060aae0172aa8984a962602a7897ca9225e2a88974a9a25c2a9896c0002620ad027c00d1010008bf00cc0002aa89842b31010008bf00cc0002a9896c2b11010008bf00cc0002a889742af1010008bf00cc0002a7897c2ad1010008bf00cc0002a689702ab1010008bf00cc0002a589802a91010008bf00cc0002a489780305530b615444b454f12c95341da54b07615241d6c5012c0e50010393011c1a84ae555011155c02e00017e01981c670d01b9c58038a9103d2a6807e12e00184c406800903933a004a97000789680607a204909943162630c5098431225f09089742409fa0380bc04ac2f312a8bd44a81350202a7009239203f899c004007017155404409a00602640aa71803f20e401284200284cc0145ec000211003609f00302740160008350bf04ae2535e1894896c02938980ac97a18f25d863897218d25a894552e0655e3094177e24f67700b000802f3d401780060e162c09389661864b78258a9801812d00c0aa60d22a8847ca9e18812e83918b405038780c4e2c01c3d50078e2802054982a553403f6780131530042097000c26203c00481c99d40364b8003cf4806d13286504c619313086484be11e]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem w5_u : ¬ FormulaSat w5_f :=
  checkW_sound w5_f (unpack 13 w5_k) 13 w5_p (by decide +kernel)

theorem w5 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb 16782920098433788136) t → 4 ≤ t :=
  lf 16782920098433788136 3 w5_r (by decide +kernel) w5_u

theorem w4 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb 16764905425042204840) t → 5 ≤ t :=
  e1 (T' := 16782920098433788136) (k := 4) 3 true 6 3 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) w5

theorem w1 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb 16764905425040107656) t → 7 ≤ t :=
  e2 (T0 := 16755898088346413192) (T1 := 16764905425042204840) (k := 5) 5 5 3 0 3 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w2 w4

theorem w0 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (tb 16909583563105167496) t → 8 ≤ t :=
  e1 (T' := 16764905425040107656) (k := 7) 4 false 1 3 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) w1

def cw : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩], 13⟩

end PEqualNP.Outside.V_meta_71385__k8

theorem PEqualNP.Outside.V_meta_71385__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583563105167496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583563105167496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_71385__k8.cw, by simp [PEqualNP.Outside.V_meta_71385__k8.cw, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩,
    PEqualNP.Outside.V_meta_71385__k8.w0⟩
