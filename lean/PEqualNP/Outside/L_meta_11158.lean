import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Order.Prod.Lex.Basic
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_11158
section
open PEqualNP.CircuitLowerBounds

def layout (C:Circuit):Prop:=
 ∀ j (g:Gate),C.gates[j]? = some g→(g.op = .and∨g.op = .or) ∧
  ∃ a b:ℕ,g.inputs=[a,b]∧a≠b∧a<14+j∧b<14+j
def weightRules (C : Circuit) (w : ℕ → ℕ) : Prop :=
 ∀ j (g : Gate) a b, C.gates[j]? = some g → g.inputs = [a,b] →
  (g.op = .and → w (14+j) ≤ w a + w b) ∧ (g.op = .or → w (14+j) ≤ min (w a) (w b))
def zeroInput (s:Bool):ℕ:=if s then 0 else 7
def oneInput (s:Bool):ℕ:=if s then 7 else 0
def incidence (x:Fin 14→Bool):Prop:=∃ p l:Fin 7,
 (p=l∨p=l+1∨p=l+3)∧x (Fin.castAdd 7 p)=true∧x (Fin.natAdd 7 l)=true
def computes (C:Circuit):Prop:=
 ∀ x:Fin 14→Bool,C.eval (List.ofFn x)=true↔incidence x
theorem wireLength (C:Circuit)(x:List Bool):(C.wires x).length=x.length+C.size:=by
 unfold Circuit.wires Circuit.size
 generalize C.gates=gs
 induction gs generalizing x with
 | nil=>simp
 | cons g gs ih=>rw [List.foldl_cons,ih]; simp; omega
theorem boundedOutput {C:Circuit}(hc:computes C):C.output<14+C.size:=by
 have yes:=(hc (fun _=>true)).mpr ⟨0,0,Or.inl rfl,rfl,rfl⟩
 by_contra! h
 change (C.wires (List.ofFn (fun _:Fin 14=>true))).getD C.output false=true at yes
 rw [List.getD_eq_default _ _ (by simpa [wireLength] using h)] at yes
 contradiction
namespace GateLowerBound
section
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Finset
abbrev O:=Fin 14
abbrev o:=Finset O
abbrev _d:=Bool
abbrev _F:=List
abbrev _ep:=@Equiv.Perm
abbrev _of{α:Type u_1}{n:Nat}(f:Fin n->α):=List.ofFn f
lemma _mg{α:Type u_1}{β:Type u_2}[DecidableEq β]{f:α->β}{s:Finset α}{b:β}:b∈s.image f<->∃a∈s,f a=b:=mem_image
lemma _mss{α:Type u_1}(a:α):a∈({a}:Finset α):=mem_singleton_self a
lemma _ms{α:Type u_1}{a b:α}:b∈({a}:Finset α)<->b=a:=mem_singleton
lemma _mf{α:Type u_1}{p:α->Prop}[DecidablePred p]{s:Finset α}{a:α}:a∈s.filter p<->a∈s/\p a:=mem_filter
lemma _cp{α:Type u_1}{s:Finset α}:0<s.card<->s.Nonempty:=card_pos
lemma _c1{α:Type u_1}{s:Finset α}:s.card=1<->∃a,s={a}:=card_eq_one
lemma _mu{α:Type u_1}[DecidableEq α]{s t:Finset α}{a:α}:a∈s∪t<->a∈s\/a∈t:=mem_union
lemma _mn{α:Type u_1}[DecidableEq α]{a:α}{s t:Finset α}:a∈s∩t<->a∈s/\a∈t:=mem_inter
lemma _md{α:Type u_1}[DecidableEq α]{s t:Finset α}{a:α}:a∈s\t<->a∈s/\a∉t:=mem_sdiff
lemma _mv{α:Type u_1}[Fintype α](x:α):x∈univ:=mem_univ x
lemma _cs{α:Type u_1}(a:α):({a}:Finset α).card=1:=card_singleton a
lemma _fnt:false≠true:=Bool.false_ne_true
lemma _lge{α:Type u_1}(l:_F α)(d:α){n:Nat}(h:n<l.length):l.getD n d=l[n]:=List.getD_eq_getElem l d h
lemma _cii{α:Type u_1}{β:Type u_2}[DecidableEq β]{s:Finset α}(f:α->β)(hf:Function.Injective f):(s.image f).card=s.card:=card_image_of_injective s hf
lemma _cij{α:Type u_1}{β:Type u_2}[DecidableEq β]{s:Finset α}{f:α->β}(hf:Set.InjOn f s):(s.image f).card=s.card:=card_image_of_injOn hf
lemma _nf(b:_d):(¬b=false)=(b=true):=Bool.not_eq_false b
def kF:_d->_d->_d->_d
 | true,a,b=>a&&b
 | false,a,b=>a||b
@[simp] lemma gop_true (a b:_d):kF true a b=(a&&b):=rfl
@[simp] lemma gop_false (a b:_d):kF false a b=(a||b):=rfl
abbrev Dag:=_F (_d×ℕ×ℕ)
def cR (D:Dag)(j:ℕ):_d:=(D.getD j (false,0,0)).1
def cj (D:Dag)(j:ℕ):ℕ:=(D.getD j (false,0,0)).2.1
def ck (D:Dag)(j:ℕ):ℕ:=(D.getD j (false,0,0)).2.2
def gl (w:_F _d) (g:_d×ℕ×ℕ):_F _d:=w ++ [kF g.1 (w.getD g.2.1 false) (w.getD g.2.2 false)]
def kD (D:Dag)(w:_F _d):_F _d:=D.foldl gl w
def val (D:Dag){n:ℕ}(x:Fin n->_d)(w:ℕ):_d:=(kD D (_of x)).getD w false
def au (n:ℕ)(D:Dag):Prop:=∀ j,j<D.length->cj D j<n+j/\ck D j<n+j/\cj D j≠ck D j
def bV (D:Dag)(w:ℕ):Finset ℕ:=(range D.length).filter (fun j=>cj D j=w\/ck D j=w)
def aF (D:Dag)(w:ℕ):ℕ:=(bV D w).card
def o7 (n:ℕ)(D:Dag):Prop:=∀ w,w+1<n+D.length->1<=aF D w
def ai (n:ℕ)(D:Dag):Prop:=au n D/\o7 n D/\D≠[]
def bH (n:ℕ)(D:Dag):ℕ:=n+D.length-1
def cl {n:ℕ}(v:Fin n):Fin n->_d:=fun i=>decide (i=v)
def ag (n:ℕ)(D:Dag)(w:ℕ):Finset (Fin n):=univ.filter (fun v=>val D (cl v) w=true)
def bn (D:Dag)(K:Finset ℕ):ℕ:=∑ w∈K,(aF D w-1)
def cD (n:ℕ)(D:Dag):Finset ℕ:=range (n+D.length-1)
def ap (n:ℕ)(D:Dag):ℕ:=bn D (cD n D)
def bd (n:ℕ)(D:Dag):ℕ:=bn D ((cD n D).filter (fun w=>(ag n D w).Nonempty))
def bL (n:ℕ)(D:Dag):ℕ:=bn D ((cD n D).filter (fun w=>¬ (ag n D w).Nonempty))
def m5 (n:ℕ)(D:Dag):Finset ℕ:=(range (n+D.length)).filter (fun w=>2<=aF D w)
def al (n:ℕ)(D:Dag):Finset (Fin n):=(m5 n D).biUnion (ag n D)
def aa (n:ℕ)(D:Dag):Finset (Fin n):=univ\al n D
def dq (n:ℕ)(D:Dag):Finset (Σ _:ℕ,ℕ):=(cD n D).sigma (fun w=>range (aF D w-1))
def da (n:ℕ)(D:Dag):Finset (Σ _:ℕ,ℕ):=(dq n D).filter (fun u=>(ag n D u.1).Nonempty)
def eK (D:Dag):Finset (ℕ×_d):=range D.length ×ˢ univ
def aw (D:Dag)(e:ℕ×_d):ℕ:=if e.2=true then ck D e.1 else cj D e.1
def aE (n:ℕ)(D:Dag)(K:Finset ℕ):Finset (ℕ×_d):=(eK D).filter (fun e=>aw D e∈K/\n+e.1∉K)
def aW (n:ℕ)(D:Dag)(K:Finset ℕ):Finset ℕ:=(range D.length).filter (fun j=>n+j∈K/\cj D j∈K/\ck D j∈K)
def gb (n:ℕ)(K:Finset ℕ):Finset ℕ:=K.filter (fun w=>w<n)
def ao (n:ℕ)(D:Dag)(T:Finset (Fin n)):Finset ℕ:=(range (n+D.length)).filter (fun w=>(ag n D w∩T).Nonempty)
def aM (n:ℕ)(D:Dag)(b:Fin n->ℕ):Prop:=∀ v∈al n D,2<=aF D (b v)/\ag n D (b v)={v}
def cz (n:ℕ)(D:Dag)(b:Fin n->ℕ):Finset (Σ _:ℕ,ℕ):=(al n D).image (fun v=>(⟨b v,0⟩:Σ _:ℕ,ℕ))
lemma ou (D:Dag)(j:ℕ)(h:j<D.length):cR D j=(D[j]).1:=by
 simp[cR,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
lemma ov (D:Dag)(j:ℕ)(h:j<D.length):cj D j=(D[j]).2.1:=by
 simp[cj,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
lemma ow (D:Dag)(j:ℕ)(h:j<D.length):ck D j=(D[j]).2.2:=by
 simp[ck,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
lemma m6 (g:_d×ℕ×ℕ)(D:Dag)(w:_F _d):kD (g::D) w=kD D (gl w g):=rfl
lemma k4 (D E:Dag)(w:_F _d):kD (D++E) w=kD E (kD D w):=by
 simp[kD,List.foldl_append]
lemma iR (w:_F _d)(g:_d×ℕ×ℕ):(gl w g).length=w.length+1:=by
 simp[gl]
lemma jr (D:Dag):∀ w:_F _d,(kD D w).length=w.length+D.length:=by
 induction D with
 | nil=>intro w;simp[kD]
 | cons g D ih=>intro w;rw[m6,ih,iR];simp;omega
lemma jZ (w:_F _d)(g:_d×ℕ×ℕ)(i:ℕ)(h:i<w.length):(gl w g).getD i false=w.getD i false:=by
 simp[gl,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
lemma j3 (D:Dag):∀(w:_F _d)(i:ℕ),i<w.length ->(kD D w).getD i false=w.getD i false:=by
 induction D with
 | nil=>intro w i _;rfl
 | cons g D ih=>
 intro w i h;rw[m6,ih _ _ (by rw[iR];omega),jZ _ _ _ h]
lemma rm (w:_F _d)(i:ℕ)(h:w.length<=i):w.getD i false=false:=by
 simp[List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
lemma jd (w:_F _d) (g:_d×ℕ×ℕ):(gl w g).getD w.length false=kF g.1 (w.getD g.2.1 false) (w.getD g.2.2 false):=by
 simp[gl,List.getD_eq_getElem?_getD]
lemma nK (D:Dag) (w:_F _d) (j:ℕ) (c:j<D.length):(kD D w).getD (w.length+j) false =kF (cR D j) ((kD (D.take j) w).getD (cj D j) false) ((kD (D.take j) w).getD (ck D j) false):=by
 have a:D=D.take j ++ D[j]:: D.drop (j+1):=by simp
 have b:(kD (D.take j) w).length=w.length+j:=by{rw[jr,List.length_take];omega};rw[ou D j c,ov D j c,ow D j c];conv_lhs=>rw[a,k4,m6]
 rw[j3 _ _ _ (by rw[iR,b];omega),<-b,jd]
lemma iS (D:Dag) (w:_F _d) (j i:ℕ) (c:i<w.length+j) (d:j<=D.length):(kD (D.take j) w).getD i false=(kD D w).getD i false:=by
 have a:D=D.take j ++ D.drop j:=by simp
 have b:(kD (D.take j) w).length=w.length+j:=by{rw[jr,List.length_take];omega};conv_rhs=>rw[a,k4]
 rw[j3 (D.drop j) (kD (D.take j) w) i (by rw[b];exact c)]
lemma bY (D:Dag){n:ℕ}(x:Fin n->_d)(i:ℕ)(h:i<n):val D x i=x ⟨i,h⟩:=by
 unfold val;rw[j3 _ _ _ (by simpa using h)];simp[List.getD_eq_getElem?_getD,h]
lemma fs (D:Dag){n:ℕ}(x:Fin n->_d)(w:ℕ)(h:n+D.length<=w):val D x w=false:=by
 unfold val;exact rm _ _ (by rw[jr];simpa using h)
lemma oe (D:Dag){n:ℕ}(x:Fin n->_d)(k w:ℕ)(a:w<n+k)(b:k<=D.length):val (D.take k) x w=val D x w:=by
 unfold val;exact iS D _ k w (by simpa using a) b
lemma cS {n:ℕ} {D:Dag} (b:au n D) (x:Fin n->_d) (j:ℕ) (a:j<D.length):val D x (n+j)=kF (cR D j) (val D x (cj D j)) (val D x (ck D j)):=by
 obtain⟨c,d,-⟩:=b j a;have h:=nK D (_of x) j a;simp only[List.length_ofFn] at h;unfold val;rw[h,iS D _ j _ (by simpa using c) a.le,iS D _ j _ (by simpa using d) a.le]
lemma iA {n:ℕ} {D:Dag} (c:au n D) (x:Fin n->_d) (f:ℕ->_d) (a:∀ i (h:i<n),f i=x ⟨i,h⟩) (e:∀ j,j<D.length->f (n+j)=kF (cR D j) (f (cj D j)) (f (ck D j))):∀ w,w<n+D.length->val D x w=f w:=by
 intro w;induction w using Nat.strong_induction_on with
 | _ w ih=>
 intro l;by_cases d:w<n;{rw[bY D x w d,a w d]}
 ·obtain⟨j,rfl⟩:∃ j,w=n+j:=⟨w - n,by omega⟩
  have b:j<D.length:=by omega
  obtain⟨g,k,-⟩:=c j b;rw[cS c x j b,e j b,ih _ g (by omega),ih _ k (by omega)]
def dQ:GateOp->_d
 | GateOp.and=>true
 | _=>false
lemma gM (D E:Dag)(k:ℕ)(h:k<D.length):(D++E).getD k (false,0,0)=D.getD k (false,0,0):=by
 simp[List.getD_eq_getElem?_getD,List.getElem?_append_left h]
lemma f9 (D:Dag)(g:_d×ℕ×ℕ):(D++[g]).getD D.length (false,0,0)=g:=by
 simp[List.getD_eq_getElem?_getD]
lemma jG {n:ℕ}{D:Dag}(d:au n D)(t:_d)(i j:ℕ)(e:i<n+D.length)(f:j<n+D.length)(b:i≠j):au n (D++[(t,i,j)]):=by
 intro k g;simp only[List.length_append,List.length_singleton] at g;by_cases g':k<D.length
 ·simp only[cj,ck,gM D _ k g']
  exact d k g'
 ·have c:k=D.length:=by omega
  subst c;simp only[cj,ck,f9];exact⟨e,f,b⟩
lemma mE {n:ℕ}{D:Dag}(c:au n D)(k:ℕ):au n (D.take k):=by
 intro j d;simp only[List.length_take] at d;have a:j<k:=by omega
 have b:j<D.length:=by omega
 have e:(D.take k).getD j (false,0,0)=D.getD j (false,0,0):=by{simp[List.getD_eq_getElem?_getD,a]};simp only[cj,ck,e];exact c j b
lemma iU {D:Dag}{w:ℕ}(h:aF D w=0)(j:ℕ)(a:j<D.length):cj D j≠w/\ck D j≠w:=by
 unfold aF bV at h;rw[card_eq_zero,filter_eq_empty_iff] at h;have:=h (mem_range.mpr a);tauto
def jt (c a:ℕ):ℕ:=if c<a then a-1 else a
def cX (c w:ℕ):ℕ:=if w<c then w else w+1
def eL (n j:ℕ)(D:Dag):Dag:=(D.eraseIdx j).map (fun g=>(g.1,jt (n+j) g.2.1,jt (n+j) g.2.2))
lemma fE (n j:ℕ)(D:Dag)(a:j<D.length):(eL n j D).length=D.length-1:=by
 simp[eL,List.length_eraseIdx,a]
lemma ms (n j:ℕ) (D:Dag) (k:ℕ) (a:cX j k<D.length):cR (eL n j D) k=cR D (cX j k) /\cj (eL n j D) k=jt (n+j) (cj D (cX j k)) /\ck (eL n j D) k=jt (n+j) (ck D (cX j k)):=by
 have e:(eL n j D).getD k (false,0,0)=((D.getD (cX j k) (false,0,0)).1,jt (n+j) (D.getD (cX j k) (false,0,0)).2.1,jt (n+j) (D.getD (cX j k) (false,0,0)).2.2):=by{simp only[eL,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eraseIdx];unfold cX at a⊢;split_ifs at a⊢<;> simp[List.getElem?_eq_getElem a]};unfold cR cj ck;rw[e];exact⟨rfl,rfl,rfl⟩
lemma j5 {n:ℕ}{D:Dag}(d:au n D)(j:ℕ)(e:j<D.length)(f:aF D (n+j)=0):au n (eL n j D):=by
 intro k g;rw[fE n j D e] at g;have g':cX j k<D.length:=by unfold cX;split_ifs <;> omega
 have h:(k<j/\cX j k=k)\/(j<=k/\cX j k=k+1):=by{unfold cX;split_ifs <;> omega};obtain⟨l,m,i⟩:=d _ g';obtain⟨ra,rb⟩:=iU f _ g';obtain⟨-,ea,eb⟩:=ms n j D k g';rw[ea,eb];generalize cX j k=k' at *
 generalize cj D k'=a at *
 generalize ck D k'=b at *
 refine⟨?_,?_,?_⟩<;> unfold jt <;> split_ifs <;> omega
lemma o_ {n:ℕ} {D:Dag} (d:au n D) (j:ℕ) (c:j<D.length) (f:aF D (n+j)=0) (x:Fin n->_d) (w:ℕ) (l:w<n+(D.length - 1)):val (eL n j D) x w=val D x (cX (n+j) w):=by
 refine iA (j5 d j c f) x (fun u=>val D x (cX (n+j) u)) (fun i g=>?_) (fun k m=>?_) w (by rw[fE n j D c];exact l)
 ·have e:cX (n+j) i=i:=by unfold cX;split_ifs <;> omega
  show val D x (cX (n+j) i)=x ⟨i,g⟩;rw[e];exact bY D x i g
 ·rw[fE n j D c] at m
  have m':cX j k<D.length:=by unfold cX;split_ifs <;> omega
  obtain⟨et,ea,eb⟩:=ms n j D k m';obtain⟨ra,rb⟩:=iU f _ m';have p:cX (n+j) (n+k)=n+cX j k:=by unfold cX;split_ifs <;> omega
  have h:∀ a,a≠n+j->cX (n+j) (jt (n+j) a)=a:=by{intro a q;unfold cX jt;split_ifs <;> omega};show val D x (cX (n+j) (n+k))=kF (cR (eL n j D) k) (val D x (cX (n+j) (cj (eL n j D) k))) (val D x (cX (n+j) (ck (eL n j D) k)));rw[p,et,ea,eb,h _ ra,h _ rb];exact cS d x _ m'
section SurplusFlow
variable {n:ℕ}{D:Dag}
lemma bP {w:ℕ}:w∈cD n D↔w+1<n+D.length:=by
 unfold cD;rw[mem_range];omega
lemma aX (j:ℕ):aw D (j,false)=cj D j:=by simp[aw]
lemma bh (j:ℕ):aw D (j,true)=ck D j:=by simp[aw]
lemma d0 (b:au n D)(w:ℕ)(h:n+D.length<=w+1):aF D w=0:=by
 unfold aF bV;rw[card_eq_zero,filter_eq_empty_iff];intro j c;have a:=mem_range.mp c;have:=b j a;omega
lemma dc (a:au n D){w:ℕ}(h:1<=aF D w):w+1<n+D.length:=by
 by_contra b;have:=d0 a w (by omega);omega
lemma d8 (P:ℕ×_d->Prop)[DecidablePred P]:((eK D).filter P).card=∑ j∈range D.length,((if P (j,false) then 1 else 0)+(if P (j,true) then 1 else 0)):=by
 rw[card_filter,eK,sum_product];refine sum_congr rfl (fun j _=>?_);rw[Fintype.sum_bool,add_comm]
lemma nN:(eK D).card=2*D.length:=by
 simp[eK,card_product,Nat.mul_comm]
lemma pV (a:au n D)(e:ℕ×_d)(b:e∈eK D):aw D e+1<n+D.length:=by
 obtain⟨j,c⟩:=e;have d:j<D.length:=by simpa[eK] using b
 have:=a j d;cases c;{rw[aX];omega};{rw[bh];omega}
lemma mF (a:au n D)(w:ℕ):aF D w=((eK D).filter (fun e=>aw D e=w)).card:=by
 rw[d8,aF,bV,card_filter];refine sum_congr rfl (fun j b=>?_);have:=(a j (mem_range.mp b)).2.2;rw[aX,bh];split_ifs <;> omega
lemma fF (b:au n D) (K:Finset ℕ):∑ w∈K,aF D w=((eK D).filter (fun e=>aw D e∈K)).card:=by
 rw[card_eq_sum_card_fiberwise (f:=aw D) (s:=(eK D).filter (fun e=>aw D e∈K)) (t:=K) (fun e a=>mem_coe.mpr (_mf.mp (mem_coe.mp a)).2)];refine sum_congr rfl (fun w c=>?_);rw[mF b,filter_filter];congr 1;ext e;simp only[_mf];constructor;{rintro⟨a,rfl⟩;exact⟨a,c,rfl⟩};{rintro⟨a,-,h⟩;exact⟨a,h⟩}
lemma eQ {K:Finset ℕ}(a:∀ w∈K,1<=aF D w):bn D K+K.card=∑ w∈K,aF D w:=by
 rw[bn,card_eq_sum_ones,<-sum_add_distrib];exact sum_congr rfl (fun w b=>Nat.sub_add_cancel (a w b))
lemma iC (h:ai n D):ap n D+n=D.length+1:=by
 obtain⟨b,d,a⟩:=h;have c:0<D.length:=List.length_pos_iff.mpr a;have i:bn D (cD n D)+(cD n D).card=∑ w∈cD n D,aF D w:=eQ (fun w f=>d w (bP.mp f));have j:∑ w∈cD n D,aF D w=2*D.length:=by{rw[fF b,filter_true_of_mem,nN];intro e g;exact bP.mpr (pV b e g)};have k:(cD n D).card=n+D.length-1:=card_range _;unfold ap;omega
lemma ee {v:Fin n}{w:ℕ}:v∈ag n D w↔val D (cl v) w=true:=by
 simp[ag]
lemma gJ (a:au n D)(x y:Fin n->_d)(b:∀ i,x i=true->y i=true)(w:ℕ):val D x w=true->val D y w=true:=by
 induction w using Nat.strong_induction_on with
 | _ w ih=>
 by_cases d:w<n;{rw[bY D x w d,bY D y w d];exact b _}
 ·by_cases g:w<n+D.length
  ·obtain⟨j,rfl⟩:∃ j,w=n+j:=⟨w-n,by omega⟩
   have c:j<D.length:=by omega
   obtain⟨e,f,-⟩:=a j c;rw[cS a x j c,cS a y j c];have h:=ih _ e;have k:=ih _ f;cases cR D j <;>
    simp only[gop_true,gop_false,Bool.and_eq_true,Bool.or_eq_true]<;> tauto
  ·rw[fs D x w (by omega)];simp
lemma dr (D:Dag)(i:Fin n):ag n D i.val={i}:=by
 ext v;rw[ee,bY D (cl v) i.val i.isLt];simp[cl,eq_comm]
lemma pc (D:Dag)(w:ℕ)(h:n+D.length<=w):ag n D w=∅:=by
 ext v;simp[ee,fs D (cl v) w h]
lemma fY (a:au n D)(j:ℕ)(b:j<D.length):ag n D (n+j)=if cR D j=true then ag n D (cj D j)∩ag n D (ck D j)
 else ag n D (cj D j)∪ag n D (ck D j):=by
 ext v;rw[ee,cS a _ j b];cases cR D j <;> simp[ee]
lemma kN (h:ai n D) (K:Finset ℕ) (g:K⊆cD n D) (b:∀ j,j<D.length->n+j∈K->cj D j∈K\/ck D j∈K):(aE n D K).card+(aW n D K).card=(gb n K).card+bn D K:=by
 obtain⟨i,k,-⟩:=h;have a:∀ w∈K,w+1<n+D.length:=fun w c=>bP.mp (g c);have p:bn D K+K.card=((eK D).filter (fun e=>aw D e∈K)).card:=by{rw[<- fF i,eQ (fun w c=>k w (a w c))]};have l:=card_filter_add_card_filter_not (s:=(eK D).filter (fun e=>aw D e∈K)) (fun e:ℕ×_d=>n+e.1∈K);rw[filter_filter,filter_filter] at l;have q:((eK D).filter (fun e=>aw D e∈K/\n+e.1∈K)).card =((range D.length).filter (fun j=>n+j∈K)).card+(aW n D K).card:=by
  rw[d8,aW,card_filter,card_filter,<- sum_add_distrib];refine sum_congr rfl (fun j f=>?_);have:=b j (mem_range.mp f);rw[aX,bh];by_cases m:n+j∈K <;> by_cases r:cj D j∈K <;> by_cases t:ck D j∈K <;>
   simp_all
 have u:K.card=(gb n K).card + ((range D.length).filter (fun j=>n+j∈K)).card:=by
  rw[<- card_filter_add_card_filter_not (s:=K) (fun w=>w<n),gb];congr 1;have d:K.filter (fun w=>¬ w<n)=((range D.length).filter (fun j=>n+j∈K)).image (fun j=>n+j):=by
   ext w;simp only[_mf,_mg,mem_range];constructor
   · rintro⟨c,v⟩
     have:=a w c;exact⟨w - n,⟨by omega,by rwa[Nat.add_sub_cancel' (by omega)]⟩,by omega⟩
   · rintro⟨j,⟨-,f⟩,rfl⟩
     exact⟨f,by omega⟩
  rw[d,_cii _ (add_right_injective n)]
 unfold aE;omega
lemma lU (T:Finset (Fin n))(a:ag n D (bH n D)∩T=∅):ao n D T⊆cD n D:=by
 intro w b;simp only[ao,_mf,mem_range] at b;rw[bP];by_contra d;have c:w=bH n D:=by unfold bH;omega
 rw[c,a] at b;exact not_nonempty_empty b.2
lemma j6 (D:Dag)(T:Finset (Fin n)):(gb n (ao n D T)).card=T.card:=by
 have a:gb n (ao n D T)=T.image (fun v:Fin n=>v.val):=by
  ext w;simp only[gb,ao,_mf,mem_range,_mg];constructor
  · rintro⟨⟨-,v,b⟩,c⟩
    have d:ag n D w={⟨w,c⟩}:=dr D ⟨w,c⟩;rw[d,_mn,_ms] at b;exact⟨v,b.2,by rw[b.1]⟩
  · rintro⟨v,b,rfl⟩
    refine⟨⟨by have:=v.isLt;omega,v,?_⟩,v.isLt⟩;rw[dr];simp[b]
 rw[a,_cii _ Fin.val_injective]
lemma co (h:ai n D) (T:Finset (Fin n)) (b:ag n D (bH n D)∩T=∅):(aE n D (ao n D T)).card+(aW n D (ao n D T)).card =T.card+bn D (ao n D T):=by
 rw[<- j6 D T];refine kN h _ (lU T b) (fun j d e=>?_);obtain⟨f,g,-⟩:=h.1 j d;simp only[ao,_mf,mem_range] at e⊢;obtain⟨v,a⟩:=e.2;rw[_mn,fY h.1 j d] at a;split_ifs at a with i
 ·rw[_mn] at a
  exact Or.inl ⟨by omega,v,_mn.mpr ⟨a.1.1,a.2⟩⟩
 ·rw[_mu] at a
  rcases a.1 with c|c;{exact Or.inl ⟨by omega,v,_mn.mpr ⟨c,a.2⟩⟩};{exact Or.inr ⟨by omega,v,_mn.mpr ⟨c,a.2⟩⟩}
lemma dW {u:Σ _:ℕ,ℕ}:u∈dq n D↔u.1∈cD n D/\u.2+1<aF D u.1:=by
 rw[dq,mem_sigma,mem_range];constructor <;> rintro⟨a,b⟩<;> exact⟨a,by omega⟩
lemma eI (n:ℕ)(D:Dag)(p:ℕ->Prop)[DecidablePred p]:((dq n D).filter (fun u=>p u.1)).card=bn D ((cD n D).filter p):=by
 have a:(dq n D).filter (fun u=>p u.1)=((cD n D).filter p).sigma (fun w=>range (aF D w-1)):=by{ext u;simp only[dq,_mf,mem_sigma];tauto};rw[a,card_sigma,bn];simp
lemma eX {v:Fin n}:v∈al n D↔∃ w,2<=aF D w/\v∈ag n D w:=by
 simp only[al,m5,mem_biUnion,_mf,mem_range];constructor;{rintro⟨w,⟨-,b⟩,a⟩;exact⟨w,b,a⟩}
 ·rintro⟨w,b,a⟩
  refine⟨w,⟨?_,b⟩,a⟩;by_contra c;rw[pc D w (by omega)] at a;exact notMem_empty v a
lemma fG {v:Fin n}:v∈aa n D↔∀ w,v∈ag n D w->aF D w<=1:=by
 rw[aa,_md,eX];constructor
 ·rintro⟨-,h⟩ w a
  by_contra c;exact h ⟨w,by omega,a⟩
 ·intro h
  refine⟨_mv v,?_⟩;rintro⟨w,a,b⟩;have:=h w b;omega
lemma je (b:Fin n->ℕ) (d:aM n D b):Set.InjOn (fun v=>(⟨b v,0⟩:Σ _:ℕ,ℕ)) (al n D:Set (Fin n)):=by
 intro v g e a h;have c:b v=b e:=congrArg Sigma.fst h;have f:=(d v g).2;rw[c,(d e a).2] at f;exact(singleton_injective f).symm
lemma eY (a:au n D)(b:Fin n->ℕ)(c:aM n D b):cz n D b⊆da n D:=by
 intro u d;obtain⟨v,e,rfl⟩:=_mg.mp d;obtain⟨h,f⟩:=c v e;have g:1<=aF D (b v):=by omega
 rw[da,_mf,dW];refine⟨⟨bP.mpr (dc a g),?_⟩,?_⟩
 ·show 0+1<aF D (b v)
  omega
 ·show(ag n D (b v)).Nonempty
  rw[f];exact singleton_nonempty v
lemma j7 (b:Fin n->ℕ)(a:aM n D b):(cz n D b).card=(al n D).card:=
 _cij (je b a)
end SurplusFlow
def cG {n:ℕ}(σ:_ep (Fin n))(w:ℕ):ℕ:=if h:w<n then (σ ⟨w,h⟩).val else w
def bo {n:ℕ}(σ:_ep (Fin n))(D:Dag):Dag:=D.map (fun g=>(g.1,cG σ g.2.1,cG σ g.2.2))
lemma gA {n:ℕ}(σ:_ep (Fin n)){w:ℕ}(h:w<n):cG σ w=(σ ⟨w,h⟩).val:=by
 simp[cG,h]
lemma en {n:ℕ}(σ:_ep (Fin n)){w:ℕ}(h:n<=w):cG σ w=w:=by
 simp[cG,Nat.not_lt.mpr h]
lemma c9 {n:ℕ}(σ:_ep (Fin n)){m:ℕ}(a:n<=m)(w:ℕ):cG σ w<m↔w<m:=by
 by_cases h:w<n
 ·rw[gA σ h]
  have:=(σ ⟨w,h⟩).isLt;constructor <;> intro <;> omega
 ·rw[en σ (Nat.not_lt.mp h)]
lemma fx {n:ℕ}(σ:_ep (Fin n))(w:ℕ):cG σ⁻¹ (cG σ w)=w:=by
 by_cases h:w<n;{rw[gA σ h,gA σ⁻¹ (σ ⟨w,h⟩).isLt];simp};{rw[en σ (Nat.not_lt.mp h),en σ⁻¹ (Nat.not_lt.mp h)]}
lemma tr_liftP_inv' {n:ℕ}(σ:_ep (Fin n))(w:ℕ):cG σ (cG σ⁻¹ w)=w:=by
 simpa using fx σ⁻¹ w
lemma iV {n:ℕ}(σ:_ep (Fin n)){a b:ℕ}:cG σ a=cG σ b↔a=b:=by
 refine⟨fun h=>?_,congrArg _⟩;have:=congrArg (cG σ⁻¹) h;rwa[fx,fx] at this
lemma cc {n:ℕ}(σ:_ep (Fin n))(D:Dag):(bo σ D).length=D.length:=by
 simp[bo]
lemma sg {n:ℕ}(σ:_ep (Fin n))(D:Dag)(j:ℕ)(a:j<D.length):cR (bo σ D) j=cR D j:=by
 rw[ou _ j (by rw[cc];exact a),ou D j a];simp[bo]
lemma oA {n:ℕ}(σ:_ep (Fin n))(D:Dag)(j:ℕ)(a:j<D.length):cj (bo σ D) j=cG σ (cj D j):=by
 rw[ov _ j (by rw[cc];exact a),ov D j a];simp[bo]
lemma oB {n:ℕ}(σ:_ep (Fin n))(D:Dag)(j:ℕ)(a:j<D.length):ck (bo σ D) j=cG σ (ck D j):=by
 rw[ow _ j (by rw[cc];exact a),ow D j a];simp[bo]
lemma jI {n:ℕ}(σ:_ep (Fin n)){D:Dag}(c:au n D):au n (bo σ D):=by
 intro j a;rw[cc] at a;obtain⟨d,e,b⟩:=c j a;rw[oA σ D j a,oB σ D j a];exact⟨(c9 σ (Nat.le_add_right n j) _).mpr d,(c9 σ (Nat.le_add_right n j) _).mpr e,fun h=>b ((iV σ).mp h)⟩
lemma lj {n:ℕ} (σ:_ep (Fin n)) {D:Dag} (d:au n D) (x:Fin n->_d) (w:ℕ):val (bo σ D) x (cG σ w)=val D (fun i=>x (σ i)) w:=by
 by_cases e:w<n+D.length
 ·refine(iA (jI σ d) x (fun w'=>val D (fun i=>x (σ i)) (cG σ⁻¹ w')) ?_ ?_ (cG σ w) ?_).trans ?_
  ·intro i c
   show val D (fun i=>x (σ i)) (cG σ⁻¹ i)=x ⟨i,c⟩;rw[gA σ⁻¹ c,bY D _ _ (σ⁻¹ ⟨i,c⟩).isLt];simp
  ·intro j b
   rw[cc] at b;show val D (fun i=>x (σ i)) (cG σ⁻¹ (n+j))=kF (cR (bo σ D) j) (val D (fun i=>x (σ i)) (cG σ⁻¹ (cj (bo σ D) j))) (val D (fun i=>x (σ i)) (cG σ⁻¹ (ck (bo σ D) j)));rw[en σ⁻¹ (Nat.le_add_right n j),sg σ D j b,oA σ D j b,oB σ D j b,fx,fx,cS d _ j b]
  ·rw[cc];exact(c9 σ (Nat.le_add_right _ _) w).mpr e
  ·show val D (fun i=>x (σ i)) (cG σ⁻¹ (cG σ w))=_
   rw[fx]
 ·have e':=Nat.not_lt.mp e
  rw[en σ (le_trans (Nat.le_add_right _ _) e'),fs _ _ _ (by rw[cc];exact e'),fs _ _ _ e']
lemma ft {n:ℕ} (σ:_ep (Fin n)) (D:Dag) (w:ℕ):aF (bo σ D) (cG σ w)=aF D w:=by
 unfold aF bV;rw[cc];congr 1;apply filter_congr;intro j b;have b':=mem_range.mp b;rw[oA σ D j b',oB σ D j b',iV,iV]
lemma nO {n:ℕ}(σ:_ep (Fin n)){D:Dag}(d:o7 n D):o7 n (bo σ D):=by
 rcases eq_or_ne D [] with rfl|b;{exact d}
 ·intro w' hw'
  rw[cc] at hw';have e:=List.length_pos_iff.mpr b;rw[<- tr_liftP_inv' σ w',ft];apply d;by_cases h:w'<n
  ·have:=(c9 σ⁻¹ le_rfl w').mpr h
   omega
  ·rw[en σ⁻¹ (Nat.not_lt.mp h)];exact hw'
lemma fd {n:ℕ}(σ:_ep (Fin n)){D:Dag}(h:ai n D):ai n (bo σ D):=⟨jI σ h.1,nO σ h.2.1,by simpa[bo] using h.2.2⟩
lemma fI {n:ℕ} (σ:_ep (Fin n)) {D:Dag} (c:au n D) (a:D≠[]) (x:Fin n->_d):val (bo σ D) x (bH n (bo σ D))=val D (fun i=>x (σ i)) (bH n D):=by
 have b:=List.length_pos_iff.mpr a;have e:bH n (bo σ D)=cG σ (bH n D):=by{rw[en σ (by unfold bH;omega)];simp[bH,cc]};rw[e,lj σ c]
lemma mG {n:ℕ}(σ:_ep (Fin n))(v:Fin n):(fun i=>cl v (σ i))=cl (σ⁻¹ v):=by
 funext i;simp only[cl,decide_eq_decide];constructor;{intro h;rw[<- h];simp};{intro h;rw[h];simp}
lemma fh {n:ℕ} (σ:_ep (Fin n)) {D:Dag} (b:au n D) (w:ℕ):ag n (bo σ D) (cG σ w)=(ag n D w).image σ:=by
 ext v;simp only[ag,_mf,_mv,true_and,_mg];rw[lj σ b,mG];constructor;{intro h;exact⟨σ⁻¹ v,h,by simp⟩};{rintro⟨a,c,rfl⟩;simpa using c}
lemma nP {n:ℕ} (σ:_ep (Fin n)) {m:ℕ} (c:n<=m) (P:ℕ->Prop) [DecidablePred P] (g:ℕ->ℕ):∑ w∈(range m).filter (fun w=>P (cG σ w)),g (cG σ w)=∑ w∈(range m).filter P,g w:=by
 refine sum_nbij' (cG σ) (cG σ⁻¹) ?_ ?_ ?_ ?_ ?_
 ·intro a b
  simp only[_mf,mem_range] at b⊢;exact⟨(c9 σ c a).mpr b.1,b.2⟩
 ·intro a b
  simp only[_mf,mem_range] at b⊢;exact⟨(c9 σ⁻¹ c a).mpr b.1,by rw[tr_liftP_inv'];exact b.2⟩
 ·intro a _;exact fx σ a
 ·intro a _;exact tr_liftP_inv' σ a
 ·intro a _;rfl
lemma eo {n:ℕ} (σ:_ep (Fin n)) (D:Dag) (P Q:ℕ->Prop) [DecidablePred P] [DecidablePred Q] (a:∀ w,Q (cG σ w)↔P w):bn (bo σ D) ((cD n (bo σ D)).filter Q)=bn D ((cD n D).filter P):=by
 rcases eq_or_ne D [] with rfl|b;{simp[bn,bo,aF,bV]}
 ·have c:=List.length_pos_iff.mpr b
  have d:n<=n+D.length - 1:=by omega
  unfold bn cD;rw[cc];exact(nP σ d Q (fun w=>aF (bo σ D) w - 1)).symm.trans (sum_congr (filter_congr fun w _=>a w) fun w _=>by rw[ft])
lemma eJ {n:ℕ} (σ:_ep (Fin n)) (D:Dag):ap n (bo σ D)=ap n D:=by
 simpa[ap] using eo σ D (fun _=>True) (fun _=>True) (fun _=>Iff.rfl)
lemma j8 {n:ℕ}(σ:_ep (Fin n)){D:Dag}(a:au n D):bd n (bo σ D)=bd n D:=eo σ D _ _ (fun w=>by rw[fh σ a];simp)
lemma j9 {n:ℕ}(σ:_ep (Fin n)){D:Dag}(a:au n D):bL n (bo σ D)=bL n D:=eo σ D _ _ (fun w=>by rw[fh σ a];simp)
lemma fZ {n:ℕ}(σ:_ep (Fin n)){D:Dag}(e:au n D):al n (bo σ D)=(al n D).image σ:=by
 ext v;simp only[al,mem_biUnion,_mg,m5,_mf,mem_range];constructor
 ·rintro⟨w',⟨g',c⟩,f⟩
  obtain⟨w,rfl⟩:∃ w,w'=cG σ w:=⟨cG σ⁻¹ w',(tr_liftP_inv' σ w').symm⟩;rw[fh σ e,_mg] at f;obtain⟨a,d,rfl⟩:=f;rw[ft] at c;rw[cc,c9 σ (Nat.le_add_right _ _)] at g';exact⟨a,⟨w,⟨g',c⟩,d⟩,rfl⟩
 ·rintro⟨a,⟨w,⟨g,c⟩,d⟩,rfl⟩
  refine⟨cG σ w,⟨?_,?_⟩,?_⟩;{rw[cc];exact(c9 σ (Nat.le_add_right _ _) w).mpr g};{rw[ft];exact c};{rw[fh σ e];exact mem_image_of_mem _ d}
lemma ep {n:ℕ}(σ:_ep (Fin n)){D:Dag}(d:au n D):aa n (bo σ D)=(aa n D).image σ:=by
 ext v
 simp only[aa,fZ σ d,_md,_mv,true_and,
 _mg]
 constructor
 ·intro h
  exact⟨σ⁻¹ v,fun e=>h ⟨σ⁻¹ v,e,by simp⟩,by simp⟩
 ·rintro⟨a,f,rfl⟩ ⟨b,g,c⟩
  exact f (σ.injective c▸g)
lemma aV (n:ℕ)(D:Dag):(aa n D).card+(al n D).card=n:=by
 have h:=card_sdiff_add_card_eq_card (subset_univ (al n D));rw[card_univ,Fintype.card_fin] at h;exact h
def cN {n:ℕ}(G:Fin n->Fin n->Prop)(x:Fin n->_d):Prop:=∃ u v:Fin n,G u v/\x u=true/\x v=true
def bJ {n:ℕ}(G:Fin n->Fin n->Prop):Prop:=(∀ u v,G u v->G v u)/\(∀ u,¬ G u u)/\(∀ v w,v≠w->∃ z,G v z/\¬ G w z) /\(∀ u v,∃ a,G u a/\a≠v)
def bk (n:ℕ)(D:Dag)(a b:ℕ):Prop:=b<n+D.length/\n<=b/\(cj D (b-n)=a\/ck D (b-n)=a)
def b4 {n:ℕ}(u z:Fin n):Fin n->_d:=fun i=>decide (i=u)||decide (i=z)
def sem_Env (n:ℕ) (G H:Fin n->Fin n->Prop) (D:Dag):Prop:=bJ H/\(∀ u v,G u v->H u v) /\(∀ x:Fin n->_d,cN G x->val D x (bH n D)=true) /\(∀ x:Fin n->_d,val D x (bH n D)=true->cN H x) /\(∀ u v:Fin n,¬ G u v->val D (b4 u v) (bH n D)=false)
abbrev dg (n:ℕ)(G:Fin n->Fin n->Prop)(D:Dag):Prop:=sem_Env n G G D
lemma ju {n:ℕ}{G:Fin n->Fin n->Prop}{D:Dag}(d:bJ G)(h:∀ x:Fin n->_d,val D x (bH n D)=true↔cN G x):dg n G D:=⟨d,fun _ _ k=>k,fun x e=>(h x).2 e,fun x e=>(h x).1 e,fun u v f=>by
 by_contra g;rw[_nf] at g;obtain⟨a,b,c,i,j⟩:=(h _).1 g;simp only[b4,Bool.or_eq_true,decide_eq_true_eq] at i j;rcases i with rfl|rfl <;> rcases j with rfl|rfl;{exact d.2.1 _ c};{exact f c};{exact f (d.1 _ _ c)}
 ·exact d.2.1 _ c⟩
def bB {n:ℕ}(v:Fin n)(x:Fin n->_d):Fin n->_d:=fun i=>decide (i=v)||x i
def bM {n:ℕ}(A:Finset (Fin n)):Fin n->_d:=fun i=>decide (i∈A)
lemma eG {α:Type}{r p:α->α->Prop}(h:∀ a b,r a b->p a b){a b:α}(c:Relation.ReflTransGen r a b):Relation.ReflTransGen p a b:=by
 induction c with
 | refl=>exact Relation.ReflTransGen.refl
 | tail _ d ih=>exact Relation.ReflTransGen.tail ih (h _ _ d)
section SemCore
variable {n:ℕ}{G H:Fin n→Fin n→Prop}{D:Dag}
lemma dd (v:Fin n)(x:Fin n->_d):∀ k,k≠v->x k=bB v x k:=by
 intro k a;simp[bB,a]
lemma dm (v:Fin n)(x:Fin n->_d):bB v x v=true:=by simp[bB]
lemma m7 {x:Fin n->_d}{u:Fin n}(b:x u=true):∀ i,cl u i=true->x i=true:=by
 intro i a;simp only[cl,decide_eq_true_eq] at a;rw[a];exact b
lemma cO (a:au n D){u:Fin n}{w:ℕ}(b:u∈ag n D w){x:Fin n->_d}(c:x u=true):val D x w=true:=gJ a (cl u) x (m7 c) w (ee.mp b)
lemma cP {v:Fin n}{w:ℕ}(a:v∈ag n D w):w<n+D.length:=by
 by_contra b;rw[pc D w (by omega)] at a;exact notMem_empty v a
lemma cB (a:au n D){j:ℕ}(b:j<D.length)(c:cR D j=true):ag n D (n+j)=ag n D (cj D j)∩ag n D (ck D j):=by
 rw[fY a j b];simp[c]
lemma cr (a:au n D){j:ℕ}(b:j<D.length)(c:cR D j=true)(s:_d):ag n D (n+j)⊆ag n D (aw D (j,s)):=by
 rw[cB a b c];cases s;{rw[aX];exact inter_subset_left};{rw[bh];exact inter_subset_right}
lemma dh (a:au n D){j:ℕ}(b:j<D.length)(s:_d):aw D (j,s)<n+j:=by
 obtain⟨c,d,-⟩:=a j b;cases s;{rw[aX];exact c};{rw[bh];exact d}
lemma pd (b:au n D){j:ℕ}(c:j<D.length)(s:_d):aw D (j,s)≠aw D (j,!s):=by
 obtain⟨-,-,a⟩:=b j c;cases s;{simpa[aw] using a};{simpa[aw] using a.symm}
lemma cM {j:ℕ} (a:j<D.length) (s:_d):bk n D (aw D (j,s)) (n+j):=by
 refine⟨by omega,by omega,?_⟩;rw[Nat.add_sub_cancel_left];cases s;{exact Or.inl (aX j).symm};{exact Or.inr (bh j).symm}
lemma jv (c:au n D) {a b:ℕ} (h:bk n D a b):a<b:=by
 obtain⟨d,e,f⟩:=h;have:=c (b - n) (by omega);omega
lemma dR {a c:ℕ}(h:bk n D a c):c-n∈bV D a:=by
 unfold bV;rw[_mf,mem_range];exact⟨by have:=h.1;have:=h.2.1;omega,h.2.2⟩
lemma ef {a c:ℕ}(h:bk n D a c):1<=aF D a:=
 _cp.mpr ⟨_,dR h⟩
lemma dS {a c c':ℕ}(b:bk n D a c)(d:bk n D a c')(e:aF D a=1):c=c':=by
 have f:=dR b;have g:=dR d;obtain⟨r,h⟩:=_c1.mp (show(bV D a).card=1 from e);rw[h,_ms] at f g;have:=b.2.1;have:=d.2.1;omega
lemma d_ (e:au n D)(x y:Fin n->_d)(v:Fin n)(f:∀ k,k≠v->x k=y k)(w:ℕ)(c:val D x w≠val D y w):Relation.ReflTransGen (fun a b=>bk n D a b/\val D x b≠val D y b) v.val w:=by
 induction w using Nat.strong_induction_on with
 | _ w ih=>
 by_cases g:w<n
 ·rw[bY D x w g,bY D y w g] at c
  have h:(⟨w,g⟩:Fin n)=v:=by{by_contra q;exact c (f _ q)};rw[<- h]
 ·by_cases d:w<n+D.length
  ·obtain⟨j,rfl⟩:∃ j,w=n+j:=⟨w-n,by omega⟩
   have i:j<D.length:=by omega
   obtain⟨r,s,-⟩:=e j i;have m:=c;rw[cS e x j i,cS e y j i] at m;by_cases p:val D x (cj D j)=val D y (cj D j)
   ·have l:val D x (ck D j)≠val D y (ck D j):=by
     intro l;apply m;rw[p,l]
    exact Relation.ReflTransGen.tail (ih _ s l) ⟨⟨d,by omega,Or.inr (by rw[Nat.add_sub_cancel_left])⟩,c⟩
   ·exact Relation.ReflTransGen.tail (ih _ r p) ⟨⟨d,by omega,Or.inl (by rw[Nat.add_sub_cancel_left])⟩,c⟩
  ·exfalso;apply c;rw[fs D x w (by omega),fs D y w (by omega)]
def j_ (n:ℕ)(D:Dag)(b v:ℕ):Prop:=b=v\/¬ Relation.ReflTransGen (fun a c=>bk n D a c/\c≠b) v (bH n D)
lemma mw (l:au n D) (x y:Fin n->_d) (v:Fin n) (e:∀ k,k≠v->x k=y k) (b:ℕ) (d:j_ n D b v.val) (i:val D x b=val D y b):val D x (bH n D)=val D y (bH n D):=by
 by_contra f;rcases d with rfl|d
 ·rw[bY D x _ v.isLt,bY D y _ v.isLt] at i
  have g:x=y:=by{funext k;by_cases j:k=v;{rw[j];exact i};{exact e k j}};exact f (by rw[g])
 ·exact d (eG (fun a c h=>⟨h.1,fun m=>h.2 (by rw[m];exact i)⟩) (d_ l x y v e _ f))
def bz (n:ℕ)(D:Dag)(a b:ℕ):Prop:=Relation.ReflTransGen (fun a c=>bk n D a c/\aF D a=1) a b
lemma ds (k:au n D){v b:ℕ}(h:bz n D v b):j_ n D b v:=by
 induction h using Relation.ReflTransGen.head_induction_on with
 | refl=>exact Or.inl rfl
 | @head a c d _ ih=>
 by_cases f:b=a;{exact Or.inl f}
 ·right
  intro l;rcases Relation.ReflTransGen.cases_head l with g|⟨c',j,e⟩
  ·have m:=d0 k a (by rw[g];unfold bH;omega)
   have p:=d.2;omega
  ·have i:c=c':=dS d.1 j.1 d.2
   subst i;rcases ih with rfl|ih;{exact j.2 rfl};{exact ih e}
lemma fy (i:au n D) (v:Fin n):∀ w,v∈ag n D w ->(∀ u,u<w->v∈ag n D u->aF D u<=1)->bz n D v.val w:=by
 intro w;induction w using Nat.strong_induction_on with
 | _ w ih=>
 intro d b;by_cases k:w<n
 ·have l:ag n D w={⟨w,k⟩}:=dr D ⟨w,k⟩
  rw[l,_ms] at d;rw[d];exact Relation.ReflTransGen.refl
 ·have m:=cP d
  obtain⟨j,rfl⟩:∃ j,w=n+j:=⟨w - n,by omega⟩;have h:j<D.length:=by omega
  have e:∀ s:_d,v∈ag n D (aw D (j,s))->bz n D v.val (n+j):=by{intro s f;have a:bk n D (aw D (j,s)) (n+j):=cM h s;have m':=dh i h s;have g:=ef a;have p:=b _ m' f;exact Relation.ReflTransGen.tail (ih _ m' f (fun u q=>b u (by omega))) ⟨a,by omega⟩};rw[fY i j h] at d;split_ifs at d with r;{exact e false (by rw[aX];exact(_mn.mp d).1)}
  ·rcases _mu.mp d with g|g
   ·exact e false (by rw[aX];exact g)
   ·exact e true (by rw[bh];exact g)
lemma dF (f:bJ G)(v:Fin n):¬ cN G (cl v):=by
 rintro⟨a,c,b,d,e⟩;simp only[cl,decide_eq_true_eq] at d e;rw[d,e] at b;exact f.2.1 _ b
lemma nQ {u v:Fin n}(a:G u v):cN G (b4 u v):=⟨u,v,a,by simp[b4],by simp[b4]⟩
lemma cs (c:bJ G)(a:sem_Env n G H D):ag n D (bH n D)=∅:=eq_empty_iff_forall_notMem.2 (fun v b=>dF a.1 v (a.2.2.2.1 _ (ee.1 b)))
lemma fk (r:bJ G)(e:au n D)(k:sem_Env n G H D)(v:Fin n)(b:ℕ)(a:j_ n D b v.val):ag n D b⊆{v}:=by
 intro u l;rw[_ms];by_contra f;obtain⟨m,p,c,-⟩:=r;obtain⟨z,g,h⟩:=c v u (Ne.symm f);have i:val D (b4 u z) b=true:=cO e l (by simp[b4]);have j:val D (bB v (b4 u z)) b=true:=cO e l (by simp[bB,b4]);have d:=mw e _ _ v (dd v (b4 u z)) b a (by rw[i,j]);have s:cN G (bB v (b4 u z)):=⟨v,z,g,dm v _,by simp[bB,b4]⟩;have q:=k.2.2.1 _ s;rw[<- d,k.2.2.2.2 u z h] at q;exact _fnt q
lemma aN {v:Fin n}:v∈aa n D↔v∉al n D:=by
 simp[aa]
lemma iF (a:au n D){v:Fin n}(b:v∈aa n D){w:ℕ}(c:v∈ag n D w):bz n D v.val w:=fy a v w c (fun u _ d=>fG.mp b u d)
lemma jh (c:bJ G) (a:au n D) (d:sem_Env n G H D) {v:Fin n} (e:v∈aa n D) {w:ℕ} (b:v∈ag n D w):ag n D w={v}:=Subset.antisymm (fk c a d v w (ds a (iF a e b))) (singleton_subset_iff.mpr b)
lemma b7 {v:Fin n}{w:ℕ}:w∈ao n D {v}↔v∈ag n D w:=by
 simp only[ao,_mf,mem_range];constructor
 ·rintro⟨-,u,a⟩
  rw[_mn,_ms] at a;exact a.2▸a.1
 ·intro h
  exact⟨cP h,v,_mn.mpr ⟨h,_mss v⟩⟩
lemma df {v:Fin n}{e:ℕ×_d}:e∈aE n D (ao n D {v})↔ e.1<D.length/\v∈ag n D (aw D e)/\v∉ag n D (n+e.1):=by
 simp only[aE,eK,_mf,mem_product,mem_range,
 _mv,and_true,b7]
lemma kG {v:Fin n}(a:v∈aa n D):bn D (ao n D {v})=0:=by
 unfold bn;refine sum_eq_zero (fun w b=>?_);have:=fG.mp a w (b7.mp b);omega
lemma eq (I:bJ G) (y:au n D) (B:sem_Env n G H D) {u v:Fin n} (C:G u v):∃ j,j<D.length/\cR D j=true/\val D (b4 u v) (n+j)=true /\u∉ag n D (n+j)/\v∉ag n D (n+j) /\∃ s:_d,u∈ag n D (aw D (j,s))/\v∉ag n D (aw D (j,s)) /\v∈ag n D (aw D (j,!s))/\u∉ag n D (aw D (j,!s)):=by
 classical
 have g:∃ w,val D (b4 u v) w=true/\u∉ag n D w/\v∉ag n D w:=⟨bH n D,B.2.2.1 _ (nQ C),by rw[cs I B];simp,by rw[cs I B];simp⟩;obtain⟨b,c,d⟩:=Nat.find_spec g;have e:∀ a,a<Nat.find g->val D (b4 u v) a=true ->u∈ag n D a\/v∈ag n D a:=by{intro a z E;by_contra l;rw[not_or] at l;exact Nat.find_min g z ⟨E,l.1,l.2⟩};generalize Nat.find g=w at b c d e;have J:w<n+D.length:=by{by_contra l;rw[fs D _ w (by omega)] at b;exact _fnt b};have L:n<=w:=by
  by_contra l;have l':w<n:=by omega
  rw[bY D _ w l'] at b;have K:ag n D w={⟨w,l'⟩}:=dr D ⟨w,l'⟩;rw[K,_ms] at c d;simp only[b4,Bool.or_eq_true,decide_eq_true_eq] at b;rcases b with h|h;{exact c h.symm};{exact d h.symm}
 obtain⟨j,rfl⟩:∃ j,w=n+j:=⟨w - n,by omega⟩;have m:j<D.length:=by omega
 obtain⟨z,F,-⟩:=y j m;have p:=b;rw[cS y _ j m] at b;rw[fY y j m] at c d;cases A:cR D j
 · exfalso
   rw[A] at b c d;simp only[gop_false,Bool.or_eq_true] at b;simp only[Bool.false_eq_true,ite_false,_mu,not_or] at c d;rcases b with h|h
   · rcases e _ z h with h'|h'
     · exact c.1 h'
     · exact d.1 h'
   · rcases e _ F h with h'|h'
     · exact c.2 h'
     · exact d.2 h'
 · rw[A] at b c d
   simp only[gop_true,Bool.and_eq_true] at b;simp only[ite_true,_mn,not_and] at c d;have f:u∉ag n D (n+j)/\v∉ag n D (n+j):=by{rw[cB y m A];simp only[_mn,not_and];exact⟨c,d⟩};refine⟨j,m,A,p,f.1,f.2,?_⟩;rcases e _ z b.1 with q|q
   · have r:u∉ag n D (ck D j):=c q
     have t:v∈ag n D (ck D j):=(e _ F b.2).resolve_left r;exact⟨false,by simpa[aw] using q,by simpa[aw] using fun h=>d h t,by simpa[aw] using t,by simpa[aw] using r⟩
   · have r:v∉ag n D (ck D j):=d q
     have x:u∈ag n D (ck D j):=(e _ F b.2).resolve_right r;exact⟨true,by simpa[aw] using x,by simpa[aw] using r,by simpa[aw] using q,by simpa[aw] using fun h=>c h x⟩
lemma ci (r:bJ G) (h:ai n D) (t:sem_Env n G H D) {v:Fin n} (B:v∈aa n D):∃ e:ℕ×_d,e.1<D.length/\cR D e.1=true/\ag n D (aw D e)={v} /\ag n D (n+e.1)=∅/\(∀ a,G v a->a∈ag n D (aw D (e.1,!e.2))) /\aE n D (ao n D {v})={e}/\aW n D (ao n D {v})=∅:=by
 have u:=h.1;have w:=co h {v} (by rw[cs r t];simp);rw[kG B,_cs] at w;have b:∀ a,G v a->∃ j s,j<D.length/\cR D j=true /\(j,s)∈aE n D (ao n D {v})/\a∈ag n D (aw D (j,!s)):=by{intro a d;obtain⟨j,C,F,-,y,-,s,I,-,J,-⟩:=eq r u t d;exact⟨j,s,C,F,df.mpr ⟨C,I,y⟩,J⟩};obtain⟨a0,z,-⟩:=r.2.2.2 v v;obtain⟨j0,s0,i,k,f,-⟩:=b a0 z;have g:(aE n D (ao n D {v})).card=1:=by{have:=_cp.mpr ⟨_,f⟩;omega};have l:aW n D (ao n D {v})=∅:=card_eq_zero.mp (by omega);obtain⟨e,m⟩:=_c1.mp g;rw[m,_ms] at f;subst f;have c:ag n D (aw D (j0,s0))={v}:=jh r u t B (df.mp (by rw[m];exact _mss _)).2.1;have p:v∉ag n D (n+j0):=(df.mp (by rw[m];exact _mss _)).2.2;refine⟨(j0,s0),i,k,c,?_,?_,m,l⟩
 ·refine eq_empty_of_forall_notMem (fun x E=>?_)
  have q:=cr u i k s0 E;rw[c,_ms] at q;exact p (q▸E)
 ·intro a d
  obtain⟨j,s,-,-,A,K⟩:=b a d;rw[m,_ms] at A;rw[Prod.mk.injEq] at A;obtain⟨rfl,rfl⟩:=A;exact K
lemma fu (b:bJ G)(h:ai n D)(c:sem_Env n G H D){u v:Fin n}(d:G u v):u∈al n D\/v∈al n D:=by
 by_contra e;rw[not_or] at e;obtain⟨eu,-,-,-,-,f,g,-⟩:=ci b h c (aN.mpr e.1);obtain⟨ev,-,-,i,-,-,k,-⟩:=ci b h c (aN.mpr e.2);obtain⟨j,r,-,-,l,m,s,y,-,z,-⟩:=eq b h.1 c d;have t:(j,s)∈aE n D (ao n D {u}):=df.mpr ⟨r,y,l⟩;have w:(j,!s)∈aE n D (ao n D {v}):=df.mpr ⟨r,z,m⟩;rw[g,_ms] at t;rw[k,_ms] at w;subst t;subst w;obtain⟨a,p,q⟩:=b.2.2.2 u v;have x:a∈ag n D (aw D (j,!s)):=f a p;rw[i,_ms] at x;exact q x
end SemCore
def cU (n:ℕ)(D:Dag)(b:Fin n->ℕ):Prop:=∀ v∈al n D,2<=aF D (b v)/\ag n D (b v)={v}/\bz n D v.val (b v) /\∀ w,2<=aF D w->v∈ag n D w->b v<=w
section SemArms
variable {n:ℕ}{G H:Fin n→Fin n→Prop}{D:Dag}
lemma dt (d:au n D){R:ℕ->ℕ->Prop}(e:∀ a b,R a b->bk n D a b){a b:ℕ}(h:Relation.ReflTransGen R a b):a<=b:=by
 induction h with
 | refl=>exact le_refl _
 | tail _ c ih=>exact le_trans ih (le_of_lt (jv d (e _ _ c)))
lemma b_ (k:bJ G) (e:au n D) (l:sem_Env n G H D):∃ b:Fin n->ℕ,cU n D b:=by
 classical
 have h:∀ v:Fin n,∃ b,v∈al n D ->2<=aF D b/\ag n D b={v}/\bz n D v.val b /\∀ w,2<=aF D w->v∈ag n D w->b<=w:=by
  intro v;by_cases d:v∈al n D
  · have a:∃ w,2<=aF D w/\v∈ag n D w:=eX.mp d
    obtain⟨m,j⟩:=Nat.find_spec a
    have c:bz n D v.val (Nat.find a):=fy e v _ j (fun u p f=>by
     have:=Nat.find_min a p;by_contra r
     exact this ⟨by omega,f⟩)
    exact⟨Nat.find a,fun _=>⟨m,Subset.antisymm (fk k e l v _ (ds e c)) (singleton_subset_iff.mpr j),c,fun w g i=>Nat.find_min' a ⟨g,i⟩⟩⟩
  · exact⟨0,fun h=>absurd h d⟩
 choose b q using h;exact⟨b,fun v d=>q v d⟩
end SemArms
section SemPaths
variable {n:ℕ}{G H:Fin n→Fin n→Prop}{D:Dag}
lemma mH (j:au n D){a c q:ℕ}(k:bz n D a c)(f:Relation.ReflTransGen (bk n D) a q):Relation.ReflTransGen (bk n D) c q\/(bz n D q c/\q≠c):=by
 revert f;induction k using Relation.ReflTransGen.head_induction_on with
 | refl=>exact fun f=>Or.inl f
 | @head a a' b d ih=>
 intro f;rcases Relation.ReflTransGen.cases_head f with g|⟨a'',l,d'⟩
 ·right
  have m:=jv j b.1;have p:=dt j (fun _ _ h=>h.1) d;refine⟨?_,by omega⟩;rw[<- g];exact Relation.ReflTransGen.head b d
 ·have i:a'=a'':=dS b.1 l b.2
  subst i;exact ih d'
lemma gR (d:au n D) (v:Fin n) {j:ℕ} (g:j<D.length) (s:_d) (l:bz n D v.val (aw D (j,!s))) (u:aF D (aw D (j,!s))=1) (x y:Fin n->_d) (m:∀ k,k≠v->x k=y k):val D x (aw D (j,s))=val D y (aw D (j,s)):=by
 by_contra p;have w:Relation.ReflTransGen (bk n D) v.val (aw D (j,s)):=eG (fun _ _ h=>h.1) (d_ d x y v m _ p);have b:bk n D (aw D (j,!s)) (n+j):=cM g (!s);have c:bk n D (aw D (j,s)) (n+j):=cM g s;have r:=dh d g s;have t:=dh d g (!s);rcases mH d l w with q|⟨q,z⟩
 ·rcases Relation.ReflTransGen.cases_head q with e|⟨c',i,a⟩
  ·exact pd d g s e.symm
  ·have f:n+j=c':=dS b i u
   subst f;have:=dt d (fun _ _ h=>h) a;omega
 ·rcases Relation.ReflTransGen.cases_head q with e|⟨q',i,a⟩
  ·exact z e
  ·have f:n+j=q':=dS c i.1 i.2
   subst f;have:=dt d (fun _ _ h=>h.1) a;omega
lemma eM (g:bJ G)(d:au n D)(h:sem_Env n G H D){i:Fin n}(j:i∈aa n D){b:ℕ}(c:bz n D i.val b)(k:2<=aF D b):ag n D b=∅:=by
 have a:=fk g d h i b (ds d c);refine eq_empty_of_forall_notMem (fun x e=>?_);have f:=a e;rw[_ms] at f;have l:=fG.mp j b (f▸e);omega
lemma jK {a t:ℕ}(f:Relation.ReflTransGen (bk n D) a t):bz n D a t\/∃ b,bz n D a b/\2<=aF D b:=by
 induction f using Relation.ReflTransGen.head_induction_on with
 | refl=>exact Or.inl Relation.ReflTransGen.refl
 | @head a a' c _ ih=>
 by_cases e:aF D a=1
 ·rcases ih with d|⟨b,d,g⟩
  ·exact Or.inl (Relation.ReflTransGen.head ⟨c,e⟩ d)
  ·exact Or.inr ⟨b,Relation.ReflTransGen.head ⟨c,e⟩ d,g⟩
 ·have:=ef c
  exact Or.inr ⟨a,Relation.ReflTransGen.refl,by omega⟩
lemma ke (a:au n D) {b:ℕ} (d:2<=aF D b) (c:ag n D b=∅):b∈(cD n D).filter (fun w=>¬ (ag n D w).Nonempty):=
 _mf.mpr ⟨bP.mpr (dc a (w:=b) (by omega)),by rw[c];exact not_nonempty_empty⟩
lemma fJ (d:au n D) (c:bL n D=0) {b:ℕ} (e:2<=aF D b):(ag n D b).Nonempty:=by
 by_contra a;rw[not_nonempty_iff_eq_empty] at a;have g:aF D b - 1<=∑ w∈(cD n D).filter (fun w=>¬ (ag n D w).Nonempty),(aF D w - 1):=single_le_sum (f:=fun w=>aF D w - 1) (fun _ _=>Nat.zero_le _) (ke d e a);unfold bL bn at c;omega
lemma gr (f:bJ G)(h:ai n D)(g:sem_Env n G H D)(a:bL n D=0){i:Fin n}(j:i∈aa n D){w:ℕ}(k:Relation.ReflTransGen (bk n D) i.val w):bz n D i.val w:=by
 rcases jK k with c|⟨b,c,d⟩;{exact c}
 ·have e:=fJ h.1 a d
  rw[eM f h.1 g j c d] at e;exact absurd e not_nonempty_empty
end SemPaths
section K4Generic
variable {n:ℕ}{G H:Fin n→Fin n→Prop}{D:Dag}
end K4Generic
namespace _B
def e8:_F (ℕ×ℕ):=[(0,7),(0,8),(0,10),(1,7),(1,9),(1,13),(2,8),(2,12),(2,13),(3,7),(3,11),(3,12),(4,10),(4,11),(4,13),(5,9),(5,10),(5,12),(6,8),(6,9),(6,11)]
def bw (x:O->_d):Prop:=∃ u v:O,(u.val,v.val)∈e8/\x u=true/\x v=true
abbrev aO (u v:O):Prop:=(u.val,v.val)∈e8\/(v.val,u.val)∈e8
def ab (u v:O):_d:=(0x5802c01600310188045002cb005802c0062031008a00580:Nat).testBit (14*u.val+v.val)
lemma ad:∀ u v:O,ab u v=true↔aO u v:=by decide +kernel
lemma bl {u v:O}:aO u v->aO v u:=Or.symm
lemma dv (u:O):¬ aO u u:=by revert u;decide +kernel
lemma ce (x:O->_d):bw x↔∃ u v:O,aO u v/\x u=true/\x v=true:=by
 constructor;{rintro⟨u,v,h,a,b⟩;exact⟨u,v,Or.inl h,a,b⟩}
 ·rintro⟨u,v,h|h,a,b⟩
  ·exact⟨u,v,h,a,b⟩
  ·exact⟨v,u,h,b,a⟩
lemma oC:∀ v w:O,v≠w ->∃ z,ab v z=true/\ab w z=false:=by decide +kernel
lemma dT (v w:O)(h:v≠w):∃ z,aO v z/\¬ aO w z:=by
 obtain⟨z,b,c⟩:=oC v w h;refine⟨z,(ad v z).mp b,fun a=>?_⟩;rw[<- ad,c] at a;exact _fnt a
def eB (S:o):Prop:=∀ u v:O,aO u v->u∈S\/v∈S
def dH (I:o):Prop:=∀ u∈I,∀ v∈I,¬ aO u v
lemma jy (I:o):dH I↔eB (univ\I):=by
 constructor
 ·intro h u v a
  by_contra b;simp only[_md,_mv,true_and,not_or,not_not] at b;exact h u b.1 v b.2 a
 ·intro h u d v e a
  rcases h u v a with c|c <;> simp[d,e] at c
def gK:_F (O×O):=[(0,7),(1,13),(2,8),(3,12),(4,11),(5,10),(6,9)]
def cp (v:O):O:=Fin.ofNat 14 (([7,13,8,12,11,10,9,0,2,6,5,4,3,1]:_F ℕ).getD v.val 0)
lemma pZ:∀ e∈gK,aO e.1 e.2:=by decide +kernel
lemma gU:∀ v:O,ab v (cp v)=true/\cp (cp v)=v:=by
 decide +kernel
lemma p5:∀ v:O,(v,cp v)∈gK\/(cp v,v)∈gK:=by
 decide +kernel
lemma iZ:(∀ e∈gK,aO e.1 e.2)/\∀ v:O,aO v (cp v) /\cp (cp v)=v/\((v,cp v)∈gK\/(cp v,v)∈gK):=⟨pZ,fun v=>⟨(ad _ _).mp (gU v).1,(gU v).2,p5 v⟩⟩
def cI (σ:_ep (O)):Prop:=∀ u v:O,aO (σ u) (σ v)↔aO u v
lemma lt {σ:_ep (O)} (h:∀ u v:O,ab (σ u) (σ v)=ab u v):cI σ:=fun u v=>by
 rw[<- ad,<-ad u v,h]
lemma p6:cI 1:=fun _ _=>Iff.rfl
lemma p7 {σ τ:_ep (O)} (hσ:cI σ) (hτ:cI τ):cI (σ*τ):=fun u v=>(hσ (τ u) (τ v)).trans (hτ u v)
lemma lZ (σ:_ep (O))(hσ:cI σ)(x:O->_d):bw (fun i=>x (σ i))↔bw x:=by
 rw[ce,ce];constructor;{rintro⟨u,v,h,a,b⟩;exact⟨σ u,σ v,(hσ u v).mpr h,a,b⟩}
 ·rintro⟨u,v,h,a,b⟩
  refine⟨σ.symm u,σ.symm v,?_,by simpa using a,by simpa using b⟩;rw[<- hσ,Equiv.apply_symm_apply,Equiv.apply_symm_apply];exact h
lemma l5 {σ:_ep (O)}(hσ:cI σ){I:o}(c:dH I):dH (I.image σ):=by
 intro u d v e;obtain⟨a,f,rfl⟩:=_mg.mp d;obtain⟨b,g,rfl⟩:=_mg.mp e;rw[hσ a b];exact c a f b g
def d3:_F (o):=[{0,1,2,3,4,5,6},{0,1,2,3,4,5},{0,1,2,3,4},{0,1,2,5,11},{0,1,2,3},{0,1,2,5},{0,1,2,11},{0,1,11,12},{0,1,2},{0,1,3},{0,1,11},{0,1},{0,9},{0}]
def bT (n:Fin 15):o:=((∅:o)::d3).getD n.val ∅
lemma fM {R:o}(h:R∈d3):∃ n:Fin 15,n≠0/\bT n=R:=by
 obtain⟨i,a,rfl⟩:=List.mem_iff_getElem.mp h;have a':i<14:=a;refine⟨⟨i+1,by omega⟩,by simp[Fin.ext_iff],?_⟩;show((∅:o)::d3).getD (i+1) ∅=d3[i];rw[List.getD_cons_succ];exact _lge _ _ a
abbrev qz (I:o):Prop:=∀ u∈I,∀ v∈I,ab u v=false
lemma pl {I:o}:qz I↔dH I:=by
 refine forall₂_congr fun u _=>forall₂_congr fun v _=>?_;rw[<- ad,Bool.not_eq_true]
lemma mN (R:o)(h:R∈d3):(R.card=7/\R={0,1,2,3,4,5,6})\/(R.card=6/\R={0,1,2,3,4,5}) \/(R.card=5/\(R={0,1,2,3,4}\/R={0,1,2,5,11})) \/(R.card=4/\(R={0,1,2,3}\/R={0,1,2,5}\/R={0,1,2,11} \/R={0,1,11,12})) \/(R.card=3/\(R={0,1,2}\/R={0,1,3}\/R={0,1,11})) \/(R.card=2/\(R={0,1}\/R={0,9}))\/(R.card=1/\R={0}):=by
 obtain⟨n,a,rfl⟩:=fM h;revert n;decide +kernel
def kg (k:Fin 20)(v:O):O:=Fin.ofNat 14 (((0x1456320cb9ad781530462ba7c9d81356402ab9c7d803546129bac78d79bcad84536102cba987d06543211256043a89cd7b2506134798acdb205316497ca8db8ca7bd943052618acdb793425061cab789d6034521ca8db976420531cb9ad781456320db97ca85316420d9bac7835461209cb8da74263510cd9ab876451230abc98d72653401dcba9876543210:Nat) >>> (4*(14*k.val+v.val))) &&& 15)
lemma p8:∀ k:Fin 20,∀ a b:O,kg k a=kg k b->a=b:=by
 decide +kernel
lemma p9:∀ k:Fin 20,∀ u v:O,ab (kg k u) (kg k v)=ab u v:=by decide +kernel
lemma p_ (k:Fin 20):∃ τ:_ep (O),cI τ/\⇑τ=kg k:=by
 have c:Function.Injective (kg k):=fun a b h=>p8 k a b h;exact⟨Equiv.ofBijective (kg k) ⟨c,Finite.injective_iff_surjective.mp c⟩,lt fun u v=>p9 k u v,rfl⟩
def qA (n:Fin 15)(w:O):Fin 20:=Fin.ofNat 20 (((0x641000001905110006ad8000000028490000100000004650000000000000001800000000000000046700000000000000403c00000000000000000000000000000000000000000000000018051000000000000011000000000000000000000000000000000100000000000000000000000000000000000000000020b649b19b90a3a420:Nat) >>> (5*(14*n.val+w.val))) &&& 31)
lemma qP:∀ n:Fin 15,∀ w:O,w∉bT n ->qz (insert w (bT n)) ->(insert w (bT n)).image (kg (qA n w))∈d3:=by decide +kernel
lemma rp (R:o)(a:R=∅\/R∈d3)(w:O)(b:w∉R)(c:dH (insert w R)):∃ τ:_ep (O),cI τ/\(insert w R).image τ∈d3:=by
 obtain⟨n,rfl⟩:∃ n:Fin 15,bT n=R:=by{rcases a with rfl|a;{exact⟨0,rfl⟩};{obtain⟨n,-,h⟩:=fM a;exact⟨n,h⟩}};obtain⟨τ,hτ,d⟩:=p_ (qA n w);exact⟨τ,hτ,by rw[d];exact qP n w b (pl.mpr c)⟩
lemma qQ (I:o):dH I ->I=∅\/∃ σ:_ep (O),cI σ/\I.image σ∈d3:=by
 induction I using Finset.induction_on with
 | empty=>intro _;exact Or.inl rfl
 | insert v J e ih=>
 intro c;have f:dH J:=fun u g w i=>
  c u (mem_insert_of_mem g) w (mem_insert_of_mem i)
 obtain⟨σ,hσ,R,j,a⟩:∃ σ:_ep (O),cI σ /\∃ R,(R=∅\/R∈d3)/\J.image σ=R:=by{rcases ih f with h|⟨σ,hσ,b⟩;{exact⟨1,p6,∅,Or.inl rfl,by simp[h]⟩};{exact⟨σ,hσ,_,Or.inr b,rfl⟩}};have d:(insert v J).image σ=insert (σ v) R:=by rw[image_insert,a]
 have k:σ v∉R:=by rw[<- a];simpa using e
 have l:dH (insert (σ v) R):=by rw[<- d];exact l5 hσ c
 obtain⟨τ,hτ,b⟩:=rp R j (σ v) k l;refine Or.inr ⟨τ*σ,p7 hτ hσ,?_⟩;rw[Equiv.Perm.coe_mul,<-image_image,d];exact b
lemma jW (I:o)(b:dH I)(a:I.Nonempty):∃ σ:_ep (O),cI σ/\I.image σ∈d3:=by
 rcases qQ I b with h|h;{exact absurd h a.ne_empty};{exact h}
lemma fe (v:O):¬ bw (fun i=>decide (i=v)):=by
 rw[ce];rintro⟨a,b,c,d,e⟩;simp only[decide_eq_true_eq] at d e;subst d;subst e;exact dv _ c
lemma iL (u v:O):bw (fun i=>decide (i=u)||decide (i=v))↔aO u v:=by
 rw[ce];constructor
 ·rintro⟨a,b,c,d,e⟩
  simp only[Bool.or_eq_true,decide_eq_true_eq] at d e;rcases d with rfl|rfl <;> rcases e with rfl|rfl;{exact absurd c (dv _)};{exact c};{exact bl c};{exact absurd c (dv _)}
 ·intro h;exact⟨u,v,h,by simp,by simp⟩
lemma fn {u v:O}(h:aO u v):bw (fun i=>decide (i=u)||decide (i=v)):=(iL u v).mpr h
lemma k9 (i:O):∃ x y:O->_d,(∀ k,k≠i->x k=y k)/\¬ bw x/\bw y:=by
 refine⟨fun k=>decide (k=cp i),fun k=>decide (k=i)||decide (k=cp i),?_,fe _,fn (iZ.2 i).1⟩;intro k a;simp[a]
def aq (D:Dag):Prop:=∀ x:O->_d,val D x (bH 14 D)=true↔bw x
lemma jj (σ:_ep (O))(hσ:cI σ){D:Dag}(h:ai 14 D)(a:aq D):ai 14 (bo σ D)/\aq (bo σ D) /\(bo σ D).length=D.length /\ap 14 (bo σ D)=ap 14 D /\bd 14 (bo σ D)=bd 14 D/\bL 14 (bo σ D)=bL 14 D /\al 14 (bo σ D)=(al 14 D).image σ /\aa 14 (bo σ D)=(aa 14 D).image σ:=by
 refine⟨fd σ h,fun x=>?_,cc σ D,eJ σ D,j8 σ h.1,j9 σ h.1,fZ σ h.1,ep σ h.1⟩;rw[fI σ h.1 h.2.2 x,a];exact lZ σ hσ x
lemma i6 (D:Dag):eB (al 14 D)↔dH (aa 14 D):=by
 have h:univ\aa 14 D=al 14 D:=by simp[aa]
 rw[jy,h]
lemma nV {D:Dag}(h:ai 14 D)(d:aq D)(e:dH (aa 14 D))(c:(aa 14 D).Nonempty):∃ D':Dag,ai 14 D'/\aq D'/\D'.length=D.length /\ap 14 D'=ap 14 D/\bd 14 D'=bd 14 D /\bL 14 D'=bL 14 D/\(al 14 D').card=(al 14 D).card /\aa 14 D'∈d3:=by
 obtain⟨σ,hσ,b⟩:=jW _ e c;obtain⟨f,g,i,j,k,l,m,n⟩:=jj σ hσ h d;refine⟨bo σ D,f,g,i,j,k,l,?_,?_⟩;{rw[m,_cii _ σ.injective]};{rw[n];exact b}
lemma nc:∀ u v:O,∃ a,ab u a=true/\a≠v:=by decide +kernel
lemma aK:bJ (fun u v:O=>aO u v):=⟨fun _ _=>bl,dv,dT,fun u v=>by
 obtain⟨a,b,c⟩:=nc u v
 exact⟨a,(ad u a).mp b,c⟩⟩
lemma aC {D:Dag}(a:aq D):dg 14 (fun u v:O=>aO u v) D:=ju aK (fun x=>(a x).trans (ce x))
lemma fo {D:Dag}(h:ai 14 D)(b:aq D):eB (al 14 D):=fun _ _ a=>fu aK h (aC b) a
lemma oi (E:Dag)(g:_d×ℕ×ℕ):cj (E++[g]) E.length=g.2.1/\ck (E++[g]) E.length=g.2.2 /\cR (E++[g]) E.length=g.1 /\∀ i,i<E.length->cj (E++[g]) i=cj E i/\ck (E++[g]) i=ck E i:=by
 refine⟨?_,?_,?_,fun i a=>?_⟩;{unfold cj;rw[f9]};{unfold ck;rw[f9]};{unfold cR;rw[f9]};{unfold cj ck;rw[gM E [g] i a];exact⟨rfl,rfl⟩}
lemma kU {m:ℕ} {E:Dag} {g:_d×ℕ×ℕ} (c:au m (E ++ [g])) (y:Fin m->_d):(∀ w,w<m+E.length->val (E ++ [g]) y w=val E y w) /\val (E ++ [g]) y (m+E.length)=kF g.1 (val E y g.2.1) (val E y g.2.2):=by
 have a:∀ w,w<m+E.length->val (E ++ [g]) y w=val E y w:=by{intro w f;have h:=oe (E ++ [g]) y E.length w f (by simp);rw[<- h];simp};refine⟨a,?_⟩;have b:E.length<(E ++ [g]).length:=by simp
 obtain⟨d,e,-⟩:=c E.length b;obtain⟨e1,e2,e3,-⟩:=oi E g;rw[cS c y E.length b,e3];rw[e1] at d;rw[e2] at e;rw[e1,e2,a _ d,a _ e]
lemma po {D:Dag} (h:ai 14 D) (c:aq D) (a:bL 14 D=0) {i:O} (d:i∈aa 14 D):∀ w,Relation.ReflTransGen (bk 14 D) i.val w->aF D w<=1:=by
 intro w f;by_contra j;have g:=eM aK h.1 (aC c) d (gr aK h (aC c) a d f) (by omega);have e:=fJ h.1 a (b:=w) (by omega);rw[g] at e;exact not_nonempty_empty e
end _B
def pm14:Fin 14→Fin 14:=fun i=>([0,1,2,3,4,5,6,7,13,12,11,10,9,8]:List (Fin 14)).getD i.val 0
def mp14 (i:ℕ):ℕ:=if h:i<14 then (pm14 ⟨i,h⟩).val else i
def stp14 (w:List Bool)(g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
theorem mp14_ge {i:ℕ}(h:14 ≤ i):mp14 i = i:=by simp [mp14,Nat.not_lt.mpr h]
theorem mp14_lt {i:ℕ}(h:i<14):mp14 i<14:=by rw [mp14,dif_pos h]; exact (pm14 ⟨i,h⟩).isLt
theorem fold14 (gs:List Gate): ∀ w w' :List Bool,w.length=w'.length→14≤w.length →
  (∀ i,w'.getD (mp14 i) false=w.getD i false) →
  ∀ i,((gs.map fun g=>(⟨g.op,g.inputs.map mp14⟩ :Gate)).foldl stp14 w').getD (mp14 i) false=(gs.foldl stp14 w).getD i false:=by
 induction gs with
 | nil=>intro w w' _ _ h i; exact h i
 | cons g gs ih =>
  intro w w' hl h9 h i
  simp only [List.map_cons,List.foldl_cons]
  apply ih
  ·simp [stp14,hl]
  ·simp [stp14]; omega
  ·intro j
   have hv:g.op.eval ((g.inputs.map mp14).map fun i=>w'.getD i false)=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h a
   simp only [stp14]
   rw [hv]
   rcases Nat.lt_trichotomy j w.length with hj | hj | hj
   ·have hj' :mp14 j<w'.length:=by
     by_cases h' :j<14
     ·have:=mp14_lt h'; omega
     ·rw [mp14_ge (by omega)]; omega
    have e:=h j
    simp only [List.getD_eq_getElem?_getD] at e ⊢
    rw [List.getElem?_append_left hj',List.getElem?_append_left hj]
    exact e
   ·subst hj
    rw [mp14_ge h9]
    simp [List.getD_eq_getElem?_getD,hl]
   ·rw [mp14_ge (by omega)]
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]
theorem geo1: ∀ a b:Fin 7,(a=b∨a=b+1∨a=b+3)→((pm14 (Fin.castAdd 7 a)).val,(pm14 (Fin.natAdd 7 b)).val)∈_B.e8:=by decide +kernel
theorem geo2: ∀ u v:Fin 14,(u.val,v.val)∈_B.e8 → ∃ a b:Fin 7,(a=b∨a=b+1∨a=b+3)∧pm14 (Fin.castAdd 7 a)=u∧pm14 (Fin.natAdd 7 b)=v:=by decide +kernel
end
section
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def packedGate (g:Bool × ℕ × ℕ):Gate:=
 ⟨if g.1 then .and else .or,[g.2.1,g.2.2]⟩
def packedCircuit (D:Dag)(o:ℕ):Circuit:=⟨D.map packedGate,o⟩
theorem packedCircuit_eval (D : Dag) (o : ℕ) (x : O → Bool) :
  (packedCircuit D o).eval (List.ofFn x) = val D x o := by
 have eq : ∀ (gs : Dag) (w : List Bool), (gs.map packedGate).foldl stp14 w = kD gs w := by
  intro gs
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
   intro w
   obtain ⟨t,a,b⟩ := g
   cases t
   ·simpa [packedGate, stp14, GateOp.eval, m6, gl] using ih (gl w (false,a,b))
   ·simpa [packedGate, stp14, GateOp.eval, m6, gl] using ih (gl w (true,a,b))
 exact congrArg (fun w : List Bool => w.getD o false) (eq D (List.ofFn x))
def originalGate (g:Gate):Bool × ℕ × ℕ:=
 (dQ g.op,mp14 (g.inputs.getD 0 0),mp14 (g.inputs.getD 1 0))
def originalDag (C:Circuit):Dag:=C.gates.map originalGate
theorem mp14_twice (i : ℕ) : mp14 (mp14 i) = i := by
 by_cases h : i < 14
 ·interval_cases i <;> rfl
 ·have he := mp14_ge (i := i) (by omega)
  simp [he]
theorem originalDag_ops {C:Circuit}(j:ℕ)(g:Gate)(hj:C.gates[j]? = some g)
  {a b:ℕ}(hi:g.inputs=[a,b]):
  cR (originalDag C) j=dQ g.op∧cj (originalDag C) j=mp14 a∧ck (originalDag C) j=mp14 b:=by
 simp [cR,cj,ck,originalDag,List.getD_eq_getElem?_getD,hj,originalGate,hi]
theorem originalDag_strict {C:Circuit}(hl:layout C):au 14 (originalDag C):=by
 intro j hj
 have hj' :j<C.gates.length:=by simpa [originalDag] using hj
 obtain ⟨-,a,b,hi,hne,ha,hb⟩:=hl j _ (List.getElem?_eq_getElem hj')
 obtain ⟨-,ea,eb⟩:=originalDag_ops j _ (List.getElem?_eq_getElem hj') hi
 have bound (i:ℕ)(hi:i<14+j):mp14 i<14+j:=by
  by_cases raw:i<14
  ·have:=mp14_lt raw; omega
  ·rwa [mp14_ge (by omega)]
 rw [ea,eb]
 exact ⟨bound a ha,bound b hb,fun eq=>hne (by simpa [mp14_twice] using congrArg mp14 eq)⟩
theorem originalDag_correct {C : Circuit} (hl : layout C) (hc : computes C) :
  ∀ x : O → Bool, val (originalDag C) x (mp14 C.output) = true ↔ _B.bw x := by
 intro y
 have hg : (originalDag C).map packedGate = C.gates.map (fun g => (⟨g.op, g.inputs.map mp14⟩ : Gate)) := by
  rw [originalDag, List.map_map]
  apply List.map_congr_left
  intro g hg
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hg
  obtain ⟨hop,a,b,hi,-⟩ := hl j g hj
  obtain hop | hop := hop <;> simp [originalGate, packedGate, hi, hop, dQ]
 rw [← packedCircuit_eval]
 change Circuit.eval ⟨(originalDag C).map packedGate, mp14 C.output⟩ (List.ofFn y) = true ↔ _
 rw [hg]
 have eq : Circuit.eval ⟨C.gates.map fun g => (⟨g.op, g.inputs.map mp14⟩ : Gate), mp14 C.output⟩ (List.ofFn y)
   = C.eval (List.ofFn fun i => y (pm14 i)) := by
  refine fold14 C.gates (List.ofFn fun i => y (pm14 i)) (List.ofFn y) (by simp) (by simp) ?_ C.output
  intro i
  by_cases hi : i < 14
  ·rw [mp14, dite_eq_left hi]
   interval_cases i <;> rfl
  ·rw [mp14_ge (by omega), List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
 rw [eq, hc]
 constructor
 ·rintro ⟨a,b,hab,ha,hb⟩
  exact ⟨_,_,geo1 a b hab,ha,hb⟩
 ·rintro ⟨u,v,huv,hu,hv⟩
  obtain ⟨a,b,hab,rfl,rfl⟩ := geo2 u v huv
  exact ⟨a,b,hab,hu,hv⟩
def dagWeightRules (D : Dag) (w : ℕ → ℕ) : Prop :=
 ∀ j, j < D.length →
  (cR D j = true → w (14+j) ≤ w (cj D j) + w (ck D j)) ∧
  (cR D j = false → w (14+j) ≤ min (w (cj D j)) (w (ck D j)))
theorem originalDag_weights {C : Circuit} (hl : layout C) {w : ℕ → ℕ} (hw : weightRules C w) :
  dagWeightRules (originalDag C) (w ∘ mp14) := by
 intro j hj
 have hj' : j < C.gates.length := by simpa [originalDag] using hj
 obtain ⟨hop,a,b,hab,-⟩ := hl j _ (List.getElem?_eq_getElem hj')
 obtain ⟨et,ea,eb⟩ := originalDag_ops j _ (List.getElem?_eq_getElem hj') hab
 have rule := hw j _ a b (List.getElem?_eq_getElem hj') hab
 rw [et,ea,eb]
 simp only [Function.comp_apply, mp14_twice, mp14_ge (show 14 ≤ 14+j by omega)]
 rcases hop with eq | eq
 ·simp [eq,dQ,rule.1 eq]
 ·simp [eq,dQ,rule.2 eq]
end
section
theorem unchangedSibling {D : Dag} (hd : au 14 D) (v : O) (x y : O → Bool)
  (hxy : ∀ k, k ≠ v → x k = y k)
  (unique : ∀ t, Relation.ReflTransGen (bk 14 D) v.val t → aF D t ≤ 1)
  (j : ℕ) (hj : j < D.length) :
  val D x (cj D j) = val D y (cj D j) ∨ val D x (ck D j) = val D y (ck D j) := by
 by_cases eq : val D x (cj D j) = val D y (cj D j)
 ·exact Or.inl eq
 right
 have path := eG (fun _ _ h => h.1) (d_ hd x y v hxy _ eq)
 have ch : bz 14 D v.val (cj D j) := by
  rcases jK path with ch | ⟨t,ht,hf⟩
  ·exact ch
  ·have hb := unique t (eG (fun _ _ h => h.1) ht)
   omega
 have cap := unique _ path
 have positive : 1 ≤ aF D (cj D j) := by simpa [aX] using ef (cM (n := 14) hj false)
 exact gR hd v hj true (by simpa [aX] using ch) (by simpa [aX] using (show aF D (cj D j) = 1 by omega)) x y hxy
theorem weightOnUniqueBranch {D:Dag}(hd:au 14 D){w:ℕ→ℕ}(hr:dagWeightRules D w)
  (v:O)(x y:O→Bool)(hxy: ∀ k,k≠v→x k=y k)
  (hx: ∀ i:O,x i=true→w i.val=0)(hy: ∀ i:O,y i=true→w i.val≤1)
  (unique: ∀ t,Relation.ReflTransGen (bk 14 D) v.val t→aF D t≤1):
  ∀ t,t<14+D.length →
   (val D x t=true→w t=0)∧(val D y t=true→w t≤1):=by
 intro t
 induction t using Nat.strong_induction_on with
 | _ t ih =>
  intro ht
  by_cases raw:t<14
  ·rw [bY D x t raw,bY D y t raw]
   exact ⟨hx ⟨t,raw⟩,hy ⟨t,raw⟩⟩
  obtain ⟨j,rfl⟩ : ∃ j,t=14+j:=⟨t-14,by omega⟩
  have hj:j<D.length:=by omega
  obtain ⟨ltL,ltR,-⟩:=hd j hj
  obtain ⟨lx,ly⟩:=ih _ ltL (by omega)
  obtain ⟨rx,ry⟩:=ih _ ltR (by omega)
  rw [cS hd x j hj,cS hd y j hj]
  obtain ⟨hand,hor⟩:=hr j hj
  cases op:cR D j
  ·simp only [gop_false,Bool.or_eq_true]
   specialize hor op
   constructor
   ·rintro (h | h)
    ·have:=lx h; omega
    ·have:=rx h; omega
   ·rintro (h | h)
    ·have:=ly h; omega
    ·have:=ry h; omega
  ·simp only [gop_true,Bool.and_eq_true]
   specialize hand op
   constructor
   ·rintro ⟨ha,hb⟩
    have:=lx ha
    have:=rx hb
    omega
   ·rintro ⟨ha,hb⟩
    obtain he | he:=unchangedSibling hd v x y hxy unique j hj
    ·have h0:=lx (he.trans ha)
     have h1:=ry hb
     omega
    ·have h0:=rx (he.trans hb)
     have h1:=ly ha
     omega
theorem forcedMarkedBranch {D:Dag}(hd:ai 14 D)(hc:_B.aq D){w:ℕ→ℕ}
  (hr:dagWeightRules D w)(a v:O)(he:_B.aO a v)(hz:w a.val=0)
  (hs:w v.val≤1)(hout:2≤w (bH 14 D)):
  ∃ t,Relation.ReflTransGen (bk 14 D) v.val t∧2≤aF D t:=by
 by_contra missing
 have unique: ∀ t,Relation.ReflTransGen (bk 14 D) v.val t→aF D t≤1:=by
  intro t ht
  by_contra hg
  exact missing ⟨t,ht,by omega⟩
 let x:=fun k:O=>decide (k=a)
 let y:=fun k:O=>decide (k=a) || decide (k=v)
 have hxy: ∀ k,k≠v→x k=y k:=by intro k hk; simp [x,y,hk]
 have hx: ∀ k:O,x k=true→w k.val=0:=by
  intro k h
  obtain rfl:k=a:=of_decide_eq_true h
  exact hz
 have hy: ∀ k:O,y k=true→w k.val≤1:=by
  intro k h
  simp only [y,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with rfl | rfl <;> omega
 have honest:=(hc y).2 ((_B.iL a v).2 he)
 have bounded:=(weightOnUniqueBranch hd.1 hr v x y hxy hx hy unique (bH 14 D)
  (by unfold bH; omega)).2 honest
 omega
end
section
open Finset
theorem sevenIneligibleEdge {D : Dag} (hd : ai 14 D) (hc : _B.aq D)
  (hs : (aa 14 D).card = 7) (a v : O) (edge : _B.aO a v) :
  a ∈ aa 14 D ∨ v ∈ aa 14 D := by
 have hind := (_B.i6 D).1 (_B.fo hd hc)
 obtain ⟨σ,aut,hcanon⟩ := _B.jW _ hind (Finset.card_pos.1 (by omega))
 have high : ∀ R ∈ _B.d3, R.card = 7 → R = ({0,1,2,3,4,5,6} : o) := by
  intro R h hbig
  rcases _B.mN _ h with h7 | h6 | h5 | h4 | h3 | h2 | h1
  ·exact h7.2
  all_goals omega
 have canon := high _ hcanon (by rwa [Finset.card_image_of_injective _ σ.injective])
 have between : ∀ i j : O, _B.aO i j →
   i ∈ ({0,1,2,3,4,5,6} : o) ∨ j ∈ ({0,1,2,3,4,5,6} : o) := by decide +kernel
 have x := between (σ a) (σ v) ((aut a v).2 edge)
 rw [← canon] at x
 have back {i : O} (hi : σ i ∈ (aa 14 D).image σ) : i ∈ aa 14 D := by
  obtain ⟨j,hj,h⟩ := Finset.mem_image.1 hi
  exact σ.injective h ▸ hj
 exact x.imp back back
end
end GateLowerBound
end
namespace GateLowerBound
open Finset
def marksAt (D:Dag)(o:ℕ):Prop:=
 ∀ s:Bool,∃ w:ℕ→ℕ,w (zeroInput s)=0∧w (oneInput s)≤1 ∧
  2≤w o∧dagWeightRules D w
theorem prefixMarks {D:Dag}{o:ℕ}(h:marksAt D o)(k:ℕ):marksAt (D.take k) o:=by
 intro s
 obtain ⟨w,z,one,out,hr⟩:=h s
 refine ⟨w,z,one,out,?_⟩
 intro j hj
 simp only [List.length_take] at hj
 have jk:j<k:=by omega
 have eq:(D.take k).getD j (false,0,0)=D.getD j (false,0,0):=by
  simp [List.getD_eq_getElem?_getD,jk]
 simpa only [cR,cj,ck,eq] using hr j (by omega)
theorem eraseMarks {D : Dag} {j o : ℕ} (hj : j < D.length) (hz : aF D (14+j) = 0)
  (next : 14+j ≤ o) (h : marksAt D (o+1)) : marksAt (eL 14 j D) o := by
 intro s
 obtain ⟨w,z,one,out,hr⟩ := h s
 have small (i : ℕ) (hi : i < 14) : cX (14+j) i = i := by simp [cX,show i<14+j by omega]
 refine ⟨w ∘ cX (14+j), ?_, ?_, ?_, ?_⟩
 ·change w (cX (14+j) (zeroInput s)) = 0
  rwa [small _ (by cases s <;> decide)]
 ·change w (cX (14+j) (oneInput s)) ≤ 1
  rwa [small _ (by cases s <;> decide)]
 ·change 2 ≤ w (cX (14+j) o)
  simpa [cX,not_lt.mpr next] using out
 ·intro k hk
  rw [fE 14 j D hj] at hk
  have old : cX j k < D.length := by unfold cX; split <;> omega
  obtain ⟨op,l,r⟩ := ms 14 j D k old
  obtain ⟨hl,hr'⟩ := iU hz (cX j k) old
  have gate : cX (14+j) (14+k) = 14+cX j k := by unfold cX; split_ifs <;> omega
  have inv (a : ℕ) (ne : a ≠ 14+j) : cX (14+j) (jt (14+j) a) = a := by
   unfold cX jt; split_ifs <;> omega
  simpa only [Function.comp_apply,gate,op,l,r,inv _ hl,inv _ hr'] using hr (cX j k) old
theorem pruneWeighted {D : Dag} (hs : au 14 D) (nn : D ≠ []) (hc : _B.aq D)
  (hm : marksAt D (bH 14 D)) :
  ∃ E : Dag, ai 14 E ∧ E.length ≤ D.length ∧ _B.aq E ∧ marksAt E (bH 14 E) := by
 generalize hn : D.length = n
 induction n using Nat.strong_induction_on generalizing D with
 | ind n ih =>
  have pos : 0 < D.length := List.length_pos_iff.mpr nn
  by_cases live : o7 14 D
  ·exact ⟨D,⟨hs,live,nn⟩,hn.le,hc,hm⟩
  ·obtain ⟨v,hv,dead⟩ : ∃ v, v+1 < 14+D.length ∧ aF D v = 0 := by
    by_contra no
    exact live (fun v hv => by by_contra small; exact no ⟨v,hv,by omega⟩)
   by_cases raw : v < 14
   ·obtain ⟨x,y,eq,hx,hy⟩ := _B.k9 ⟨v,raw⟩
    have diff : val D x (bH 14 D) ≠ val D y (bH 14 D) :=
     fun e => hx ((hc x).mp (e ▸ (hc y).mpr hy))
    rcases (d_ hs x y ⟨v,raw⟩ eq _ diff).cases_head with same | ⟨_,step,_⟩
    ·change v=bH 14 D at same; unfold bH at same; omega
    ·have use : 1 ≤ aF D v := ef step.1
     omega
   ·obtain ⟨j,rfl⟩ : ∃ j, v=14+j := ⟨v-14,by omega⟩
    let E := eL 14 j D
    have hj : j < D.length := by omega
    have len : E.length=D.length-1 := fE 14 j D hj
    have nn' : E ≠ [] := by intro e; rw [e,List.length_nil] at len; omega
    have eq : bH 14 E + 1 = bH 14 D := by unfold bH; omega
    have later : 14+j ≤ bH 14 E := by unfold bH; omega
    have hE : _B.aq E := by
     intro x
     rw [o_ hs j hj dead x (bH 14 E) (by unfold bH; omega)]
     simpa only [cX,ite_eq_right (not_lt.mpr later),eq] using hc x
    have obey : marksAt E (bH 14 E) :=
     eraseMarks hj dead later (eq.symm ▸ hm)
    obtain ⟨T,hT,lt,good,marks⟩ := ih E.length (by omega) (j5 hs j hj dead) nn' hE obey rfl
    exact ⟨T,hT,by omega,good,marks⟩
theorem padWeightedOnce {D : Dag} (hl : ai 14 D) (hc : _B.aq D) (hm : marksAt D (bH 14 D)) :
  ∃ E : Dag, ai 14 E ∧ E.length=D.length+1 ∧ _B.aq E ∧ marksAt E (bH 14 E) := by
 have pos : 0 < D.length := List.length_pos_iff.mpr hl.2.2
 let j := D.length-1
 have hj : j<D.length := by dsimp [j]; omega
 let old := bH 14 D
 have eo : old=14+j := by dsimp [old,bH,j]; omega
 let l := cj D j
 let t := cR D j
 let g := (t,old,l)
 let E := D++[g]
 have len : E.length=D.length+1 := by simp [E]
 have left : l<old := eo ▸ (hl.1 j hj).1
 have inside : old<14+D.length := by omega
 have strict : au 14 E := jG hl.1 t old l inside (by omega) (by omega)
 have newout : bH 14 E = 14+D.length := by unfold bH; omega
 have xport (w : ℕ) (used : 1 ≤ aF D w) : 1 ≤ aF E w := by
  obtain ⟨k,mem⟩ := Finset.card_pos.mp used
  obtain ⟨hr,src⟩ := Finset.mem_filter.mp mem
  have hk := Finset.mem_range.mp hr
  apply Finset.card_pos.mpr
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
  simpa only [E,cj,ck,gM D [g] k hk] using src
 have lastuse : 1 ≤ aF E old := by
  apply Finset.card_pos.mpr
  refine ⟨D.length,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inl ?_⟩⟩
  simp [E,cj,g,f9]
 refine ⟨E,⟨strict,?_,by simp [E]⟩,len,?_,?_⟩
 ·intro w hw
  by_cases e : w = old
  ·simpa only [e] using lastuse
  ·exact xport w (hl.2.1 w (by dsimp [old,bH] at e; omega))
 ·intro x
  rw [newout,(_B.kU strict x).2]
  have first := cS hl.1 x j hj
  change val D x (14+j) = kF t (val D x l) (val D x (ck D j)) at first
  change kF t (val D x old) (val D x l) = true ↔ _
  have equal : kF t (val D x old) (val D x l) = val D x old := by
   rw [eo,first]
   cases t <;> cases val D x l <;> cases val D x (ck D j) <;> rfl
  rw [equal]; exact hc x
 ·intro s
  obtain ⟨w,z,one,out,rules⟩ := hm s
  let w' := fun i => if i=14+D.length then w old else w i
  have prior (i : ℕ) (hi : i<14+D.length) : w' i=w i := by simp [w',ne_of_lt hi]
  refine ⟨w',?_,?_,?_,?_⟩
  ·rwa [prior _ (by cases s <;> change _ < 14+D.length <;> simp [zeroInput] <;> omega)]
  ·rwa [prior _ (by cases s <;> change _ < 14+D.length <;> simp [oneInput] <;> omega)]
  ·simpa [newout,w'] using out
  ·intro k hk
   by_cases before : k<D.length
   ·obtain ⟨a,b,_⟩ := hl.1 k before
    simp only [E,cR,cj,ck,gM D [g] k before]
    change (cR D k=true → w' (14+k) ≤ w' (cj D k)+w' (ck D k)) ∧
     (cR D k=false → w' (14+k) ≤ min (w' (cj D k)) (w' (ck D k)))
    rw [prior (14+k) (by omega),prior (cj D k) (by omega),prior (ck D k) (by omega)]
    exact rules k before
   ·have eq : k=D.length := by omega
    subst k
    simp only [E,cR,cj,ck,f9,g,prior old inside,prior l (by omega)]
    change (t=true → w' (14+D.length) ≤ w old+w l) ∧
     (t=false → w' (14+D.length) ≤ min (w old) (w l))
    simp only [w',ite_eq_left rfl]
    refine ⟨fun _ => Nat.le_add_right _ _,fun op => le_min le_rfl ?_⟩
    exact (eo ▸ (rules j hj).2 op).trans (min_le_left _ _)
theorem padWeighted {D:Dag}(hl:ai 14 D)(hc:_B.aq D)(hm:marksAt D (bH 14 D))
  (n:ℕ): ∃ E:Dag,ai 14 E∧E.length=D.length+n∧_B.aq E∧marksAt E (bH 14 E):=by
 induction n with
 | zero=>exact ⟨D,hl,by omega,hc,hm⟩
 | succ n ih =>
  obtain ⟨T,hT,len,ct,mt⟩:=ih
  obtain ⟨E,hE,more,ce,me⟩:=padWeightedOnce hT ct mt
  exact ⟨E,hE,by omega,ce,me⟩
theorem normalizedWeightedDag {C:PEqualNP.CircuitLowerBounds.Circuit}
  (hl:layout C)(hc:computes C)(size:C.size≤27)
  (hw: ∀ s:Bool,∃ w:ℕ→ℕ,w (zeroInput s)=0∧w (oneInput s)≤1 ∧
   2≤w C.output∧weightRules C w):
  ∃ E:Dag,ai 14 E∧E.length=27∧_B.aq E∧marksAt E (bH 14 E):=by
 let D:=originalDag C
 let o:=mp14 C.output
 have strict:au 14 D:=originalDag_strict hl
 have correct: ∀ x:O→Bool,val D x o=true↔_B.bw x:=originalDag_correct hl hc
 have marks:marksAt D o:=by
  intro s
  obtain ⟨w,z,one,out,hr⟩:=hw s
  refine ⟨w∘mp14,?_,?_,?_,originalDag_weights hl hr⟩
  ·cases s <;> exact z
  ·cases s <;> exact one
  ·change 2≤w (mp14 (mp14 C.output))
   rwa [mp14_twice]
 have len:D.length=C.size:=by simp [D,originalDag,PEqualNP.CircuitLowerBounds.Circuit.size]
 have ob:o<14+D.length:=by
  have:=boundedOutput hc
  by_cases raw:C.output<14
  ·have high:=mp14_lt raw; dsimp [o]; omega
  ·dsimp [o]; rw [mp14_ge (by omega)]; omega
 have gate:14≤o:=by
  by_contra! raw
  obtain ⟨v,ne⟩:=(show ∀ i:O,∃ v:O,i≠v by decide) ⟨o,raw⟩
  obtain ⟨x,y,agree,no,yes⟩:=_B.k9 v
  have lit:=agree ⟨o,raw⟩ ne
  exact no ((correct x).mp (by rw [bY D x o raw,lit,←bY D y o raw]; exact (correct y).mpr yes))
 let n:=o-14+1
 let T:=D.take n
 have take:n≤D.length:=by dsimp [n]; omega
 have tl:T.length=n:=by simp [T,Nat.min_eq_left take]
 have tout:bH 14 T=o:=by unfold bH; dsimp [n] at tl; omega
 have cp:_B.aq T:=by
  intro x
  rw [tout,oe D x n o (by dsimp [n]; omega) take]
  exact correct x
 have tp:T≠[]:=by intro eq; rw [eq,List.length_nil] at tl; dsimp [n] at tl; omega
 obtain ⟨P,hp,pl,pc,pm⟩:=pruneWeighted (mE strict n) tp cp (tout.symm ▸ prefixMarks marks n)
 change P.length≤T.length at pl
 obtain ⟨E,he,el,ce,me⟩:=padWeighted hp pc pm (27-P.length)
 exact ⟨E,he,by omega,ce,me⟩
end GateLowerBound
open PEqualNP.Outside.L_meta_11158.GateLowerBound renaming O → F0,o → S0,_ep → eP,_of → lO,kF → dm,Dag → aJ,cR → bf,cj → aZ,ck → aY,gl → ep,kD → wl,au → aV,bV → bL,aF → aS,o7 → fA,ai → a9,bH → aO,cl → single,ag → O,bn → cd,cD → bY,ap → bH,bL → bu,m5 → iQ,al → aW,aa → aN,dq → cq,da → dr,eK → bc,aw → W,aM → cn,cz → dD,ou → hV,ov → fa,ow → fg,m6 → iE,k4 → jy,iR → jf,jr → ig,jZ → nU,j3 → gR,rm → o5,jd → m7,nK → pX,iS → jw,bY → ck,fs → dS,cS → cu,iA → gS,iU → im,jt → dW,eL → dI,fE → ii,bP → cz,aX → bP,bh → bU,d0 → gY,dc → ew,d8 → jd,nN → mn,pV → oj,mF → gb,fF → k8,eQ → kb,iC → jm,ee → bD,gJ → el,dr → du,pc → kE,dW → dh,eI → iZ,eX → gq,je → ka,eY → gL,j7 → kH,cG → b3,gA → ir,aV → db,bJ → bI,b4 → aL,bB → bs,bM → bt,eG → dt,dd → eM,dm → d7,m7 → mv,cO → cf,dh → bv,pd → mz,cM → b4,jv → fG,dR → fV,dS → cY,d_ → gt,j_ → fK,mw → k5,bz → aU,ds → c9,dF → go,cU → dz,dt → bV,mH → gj,gR → kc
open PEqualNP.Outside.L_meta_11158.GateLowerBound (gop_true gop_false val cN bk)
open PEqualNP.Outside.L_meta_11158.GateLowerBound._B renaming e8 → je,bw → eA,aO → aH,ab → aQ,ad → aK,bl → bh,dv → bW,ce → f5,eB → jl,dH → d5,cI → dv,lt → jr,p6 → oS,p7 → oi,l5 → pC,d3 → dw,bT → df,fM → jh,qz → ki,pl → o8,kg → eV,p8 → mJ,p9 → nL,p_ → pp,qA → kY,qP → pL,rp → pl,qQ → np,jW → pi,iL → ds,fn → jH,aq → be,aO → HG
section
namespace Fano
section
open PEqualNP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Finset Relation
abbrev A0:=Nat×Bool
abbrev P0:=Σ _:Nat,Nat
abbrev mS:=@Finset.mem_singleton
abbrev mF:=@Finset.mem_filter
abbrev mR:=@Finset.mem_range
abbrev cO:=@Finset.card_pos
abbrev nE:=@Finset.notMem_empty
abbrev sJ:=@Finset.singleton_injective
abbrev bO:=@Bool.or_eq_true
abbrev dT:=@decide_eq_true_eq
abbrev oL:=@Or.inl
abbrev oR:=@Or.inr
abbrev sI:=@Nat.strong_induction_on
abbrev cH:=@Relation.ReflTransGen.cases_head
abbrev rH:=@Relation.ReflTransGen.head
abbrev rG:=@Relation.ReflTransGen
abbrev au:=@Finset.card_sigma
lemma o {P:Prop}(h:P:=by decide):P:=h
lemma Y {P:Prop}(h:P:=by omega):P:=h
lemma aa {P:Prop}(h:P:=by decide +kernel):P:=h
lemma ab {P:Prop}(h:P:=by simp):P:=h
section SurplusFlow
variable {n:Nat}{D:aJ}
lemma md (h:a9 n D)(w:Nat)(hw:w<n+D.length):rG (λa b=>b<n+D.length/\n≤b/\(aZ D (b-n)=a\/aY D (b-n)=a)) w (aO n D):=by
 obtain ⟨r,hL,-⟩:=h;generalize hk:n+D.length-w=k;induction k using sI generalizing w with
 | _ k ih=>
 by_cases p:w+1=n+D.length
 ·have l:w=aO n D:=by unfold aO;omega
  rw[l]
 ·obtain ⟨j,m⟩:=cO.mp (hL w Y);simp only[bL,mF,mR] at m;have hs:=r j m.1;refine rH (b:=n+j) ⟨Y,Y,?_⟩
   (ih (n+D.length-(n+j)) Y (n+j) Y rfl)
  simpa using m.2
lemma nf (k:aV n D)(w:Nat):val D (λ_:Fin n=>false) w=false:=by
 by_cases h:w<n+D.length
 ·exact gS k _ (λ_=>false) (λ_ _=>rfl)
   (λj _=>by cases bf D j<;>rfl) w h
 ·exact dS D _ w Y
lemma jR (n:Nat)(D:aJ):(cq n D).card=bH n D:=by rw[cq,au,bH,cd];simp
end SurplusFlow
def bG (n:Nat)(G:Fin n->Fin n->Prop)(D:aJ):Prop:=
 ∀x:Fin n->Bool,val D x (aO n D)=true<->cN G x
section SemCore
variable {n:Nat}{G:Fin n→Fin n→Prop}{D:aJ}
lemma ia (v:Fin n)(x:Fin n->Bool):∀i,x i=true->bs v x i=true:=by intro i h;simp[bs,h]
end SemCore
lemma bl {D:aJ}(hD:be D):bG 14 (λu v:F0=>aH u v) D:=
 λx=>(hD x).trans (f5 x)
section SemArms
variable {n:Nat}{G:Fin n→Fin n→Prop}{D:aJ}
lemma cX {b:Fin n->Nat}(hb:dz n D b):cn n D b:=
 λv hv=>⟨(hb v hv).1,(hb v hv).2.1⟩
end SemArms
section SemPaths
variable {n:Nat}{G:Fin n→Fin n→Prop}{D:aJ}
lemma gc (r:aV n D)(p:bG n G D)(x:Fin n->Bool)(v:Fin n)(b:Nat)(k:fK n D b v.val)(h0:¬cN G x)(h1:cN G (bs v x)):val D x b=false/\val D (bs v x) b=true:=by
 have l:val D x b≠val D (bs v x) b:=(by intro m;have h2:=k5 r x _ v (eM v x) b k m;exact h0 ((p x).mp (by rw[h2];exact (p _).mpr h1)));have h:=el r x (bs v x) (ia v x) b;cases hx:val D x b
 ·refine ⟨rfl,?_⟩;cases hy:val D (bs v x) b
  ·exact absurd (hx.trans hy.symm) l
  ·rfl
 ·exact absurd (hx.trans (h hx).symm) l
end SemPaths
local instance instDecAdj4874 (a b:F0):Decidable (aH a b):=
 decidable_of_iff (aQ a b=true) (aK a b)
end
section
open Finset
def clearInput (z:F0)(x:F0→Bool):F0→Bool:=fun i=>if i=z then false else x i
def critical (p l:F0)(v:F0):Bool:=
 (aQ v l && decide (v≠p)) || (aQ v p && decide (v≠l))
lemma criticalFacts (p l:F0)(hp:aH p l):
  (¬ cN HG (critical p l)) ∧
  ∀ z:F0,∃ t:F0,aH z t ∧ ∀ u:F0,
   clearInput z (critical p l) u=true → ¬ aH u t:=by
 have finite: ∀ p l:F0,aQ p l=true →
   (∀ u v:F0,critical p l u=true→critical p l v=true→aQ u v=false) ∧
   (∀ z:F0,∃ t:F0,aQ z t=true ∧ ∀ u:F0,
    clearInput z (critical p l) u=true→aQ u t=false):=by
  decide +kernel
 obtain ⟨hn,hw⟩:=finite p l ((aK p l).mpr hp)
 constructor
 ·rintro ⟨u,v,huv,h1,h2⟩
  have a:=hn u v h1 h2
  have b:=(aK u v).mpr huv
  simp_all
 ·intro z
  obtain ⟨t,h1,h2⟩:=hw z
  exact ⟨t,(aK z t).mp h1,fun u hu h=>by
   have k:=h2 u hu
   have k':=(aK u t).mpr h
   simp_all⟩
end
namespace Surplus
open Finset
inductive Mode where
 | pass | label (z:F0) | extra
 deriving DecidableEq
def uses (D:aJ)(w:Nat):=aS D w+if w=aO 14 D then 1 else 0
theorem wires {D:aJ}(h:a9 14 D)(f:Nat→Nat):
  (∑j∈range D.length,(f (aZ D j)+f (aY D j)))+f (aO 14 D) =
   (∑w∈range 14,aS D w*f w) + ∑j∈range D.length,uses D (14+j)*f (14+j):=by
 have bounds (e:A0)(he:e∈bc D):W D e∈range (14+D.length):=by
  have ej:=mem_range.mp (mem_product.mp he).1
  have lt:=bv h.1 ej e.2
  exact mem_range.mpr (by rcases e with ⟨j,s⟩;dsimp at *;omega)
 have grouped:=sum_fiberwise_of_maps_to' bounds f
 simp only [sum_const,nsmul_eq_mul,←gb h.1] at grouped
 have ins:(∑e∈bc D,f (W D e))=∑j∈range D.length,(f (aZ D j)+f (aY D j)):=by
  rw [bc,sum_product]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp [W,add_comm]
 simp only [Nat.cast_id] at grouped
 rw [ins] at grouped
 have outIn:aO 14 D<14+D.length:=by unfold aO;omega
 have all:(∑w∈range (14+D.length),uses D w*f w)=
   (∑w∈range (14+D.length),aS D w*f w)+f (aO 14 D):=by
  simp [uses,add_mul,ite_mul,sum_add_distrib,outIn]
 rw[←grouped,←all,Finset.sum_range_add,Nat.add_right_cancel_iff]
 apply sum_congr rfl
 intro w hw
 have wl:=mem_range.mp hw
 have n:D.length≠0:=by simpa using h.2.2
 have neq:w≠aO 14 D:=by unfold aO;omega
 simp [uses,neq]
def Named (D:aJ)(b:F0→Nat)(w:Nat):=∃ x∈aW 14 D,b x=w
def Residual (D:aJ)(b:F0→Nat)(w:Nat):=
 14≤w∧w<aO 14 D∧2≤aS D w ∧ ¬Named D b w
noncomputable def classify (D:aJ)(b:F0→Nat)(w:Nat):Mode:=
 open Classical in
 if 14≤w∧w<aO 14 D∧2≤aS D w then
  if n:Named D b w then .label (Classical.choose n) else .extra
 else .pass
theorem is_extra (D:aJ)(b:F0→Nat)(w:Nat):
  classify D b w=.extra↔Residual D b w:=by
 classical
 unfold classify Residual
 split <;> rename_i h
 ·split <;> simp_all
 ·simp_all
end Surplus
namespace Holes
section
open Finset Surplus
inductive Term where
 | zero | raw (x:F0) | hole (w:Nat) | gate (k:Bool)(l r:Term)
def Term.eval (x:F0→Bool) (y:Nat→Bool) : Term→Bool
 | .zero => false | .raw z => x z | .hole w => y w
 | .gate k l r => dm k (l.eval x y) (r.eval x y)
def Term.count (v:F0⊕Nat):Term→Nat
 | .zero=>0 | .raw z=>if v=.inl z then 1 else 0
 | .hole w=>if v=.inr w then 1 else 0
 | .gate _ l r=>l.count v+r.count v
def Term.erase (z:F0) : Term→Term
 | .raw y => if y=z then .zero else .raw y
 | .gate k l r => .gate k (l.erase z) (r.erase z)
 | t => t
theorem Term.erase_eval (t:Term)(z:F0)(x:F0→Bool)(y:Nat→Bool):
  (t.erase z).eval x y=t.eval (clearInput z x) y:=by
 induction t with
 | zero=>rfl
 | hole=>rfl
 | raw i=>by_cases e:i=z <;> simp [Term.erase,Term.eval,clearInput,e]
 | gate _ _ _ a b=>simp [Term.eval,Term.erase,a,b]
theorem Term.erase_count (t:Term)(z:F0)(a:F0⊕Nat):
  (t.erase z).count a=if a=.inl z then 0 else t.count a:=by
 induction t with
 | zero=>simp [Term.erase,Term.count]
 | hole w=>by_cases e:a=.inl z <;> simp [Term.erase,Term.count,e]
 | raw i=>by_cases e:i=z <;> by_cases f:a=.inl z <;> simp_all [Term.erase,Term.count,eq_comm]
 | gate _ _ _ h j=>simp only [Term.erase,Term.count,h,j]; by_cases e:a=.inl z <;> simp [e]
def feed (w:Nat):Mode→Term→Term
 | .pass,t=>t | .label z,_ => .raw z | .extra,_ => .hole w
def residual:Mode→Term→Term
 | .label z,t=>t.erase z | _,_ => .zero
def definition:Mode→Term→Term
 | .extra,t=>t | _,_ => .zero
def pre (D:aJ) (m:Nat→Mode) (w:Nat) : Term :=
 if isRaw:w<14 then .raw ⟨w,isRaw⟩
 else if earlier:aZ D (w-14)<w ∧ aY D (w-14)<w then
  .gate (bf D (w-14))
   (feed (aZ D (w-14)) (m (aZ D (w-14))) (pre D m (aZ D (w-14))))
   (feed (aY D (w-14)) (m (aY D (w-14))) (pre D m (aY D (w-14))))
 else .zero
termination_by w
theorem pre_raw (D:aJ)(m:Nat→Mode)(x:F0):pre D m x.val=.raw x:=by
 rw [pre];simp [x.isLt]
theorem pre_gate {D:aJ} (wf:aV 14 D) (m:Nat→Mode) (j:Nat) (hj:j<D.length) :
  pre D m (14+j)=.gate (bf D j) (feed (aZ D j) (m (aZ D j)) (pre D m (aZ D j)))
   (feed (aY D j) (m (aY D j)) (pre D m (aY D j))) := by
 rw [pre];have a:=wf j hj
 simp [show ¬14+j<14 by omega,show 14+j-14=j by omega,a.1,a.2.1]
def reset (m:Mode)(x:F0→Bool)(t:Bool):Bool:=
 match m with | .label z=>x z | _=>t
def sim (D:aJ)(m:Nat→Mode)(x:F0→Bool)(w:Nat):Bool:=
 if isRaw:w<14 then x ⟨w,isRaw⟩
 else if earlier:aZ D (w-14)<w∧aY D (w-14)<w then
  dm (bf D (w-14))
   (reset (m (aZ D (w-14))) x (sim D m x (aZ D (w-14))))
   (reset (m (aY D (w-14))) x (sim D m x (aY D (w-14))))
 else false
termination_by w
theorem sim_raw (D:aJ)(m:Nat→Mode)(x:F0→Bool)(z:F0):
  sim D m x z.val=x z:=by rw [sim];simp [z.isLt]
theorem sim_gate {D:aJ} (wf:aV 14 D) (m:Nat→Mode) (x:F0→Bool) (j:Nat) (hj:j<D.length) :
  sim D m x (14+j)=dm (bf D j) (reset (m (aZ D j)) x (sim D m x (aZ D j)))
   (reset (m (aY D j)) x (sim D m x (aY D j))) := by
 rw [sim];have a:=wf j hj
 simp [show ¬14+j<14 by omega,show 14+j-14=j by omega,a.1,a.2.1]
theorem definition_exact {D:aJ} (wf:aV 14 D) (m:Nat→Mode) (x:F0→Bool) :
  ∀ w<14+D.length, (pre D m w).eval x (sim D m x)=sim D m x w := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw
  by_cases raw':w<14
  ·let i:F0:=⟨w,raw'⟩
   rw [show pre D m w=.raw i from pre_raw D m i,show sim D m x w=x i from sim_raw D m x i];rfl
  ·let j:=w-14
   have eq:w=14+j:=by dsimp[j];omega
   have hj:j<D.length:=by dsimp[j];omega
   have a:=wf j hj
   have get (u:Nat) (hu:u<w) : (feed u (m u) (pre D m u)).eval x (sim D m x)=
     reset (m u) x (sim D m x u) := by
    cases k:m u with
    | pass => exact ih u hu (by omega)
    | extra => rfl
    | label _ => rfl
   rw [eq,pre_gate wf m j hj,sim_gate wf m x j hj,Term.eval,get _ (by omega),get _ (by omega)]
theorem pre_congr {D:aJ} (wf:aV 14 D) (m:Nat→Mode) (x:F0→Bool) (y y':Nat→Bool) :
  ∀ w<14+D.length,(∀u<w,m u=.extra → y u=y' u) →
   (pre D m w).eval x y=(pre D m w).eval x y' := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw same
  by_cases raw':w<14
  ·let i:F0:=⟨w,raw'⟩
   rw [show pre D m w=.raw i from pre_raw D m i];rfl
  ·let j:=w-14
   have eq:w=14+j:=by dsimp[j];omega
   have hj:j<D.length:=by dsimp[j];omega
   have a:=wf j hj
   have get (u:Nat) (hu:u<w) : (feed u (m u) (pre D m u)).eval x y=
     (feed u (m u) (pre D m u)).eval x y' := by
    cases k:m u with
    | pass => exact ih u hu (by omega) (fun v hv=>same v (by omega))
    | extra => exact same u hu k
    | label _ => rfl
   rw [eq,pre_gate wf m j hj,Term.eval,Term.eval,get _ (by omega),get _ (by omega)]
theorem earlier_branch {D:aJ} (wf:aV 14 D) {a b u:Nat} (chain:aU 14 D a b)
  (path:Relation.ReflTransGen (bk 14 D) a u) (earlier:u<b) : aS D u=1 := by
 induction path using Relation.ReflTransGen.head_induction_on with
 | refl =>
  rcases cH chain with eq|⟨c,hc,_⟩
  ·omega
  ·exact hc.2
 | @head a c edge _ ih =>
  have le:a≤u:=bV wf (fun _ _ h=>h) (Relation.ReflTransGen.head edge ‹_›)
  rcases cH chain with eq|⟨d,hd,rest⟩
  ·omega
  ·have same:c=d:=cY edge hd.1 hd.2
   exact ih (same ▸ rest)
theorem extra_independent {D:aJ}(wf:aV 14 D){z:F0}{b w:Nat}(chain:aU 14 D z.val b)
  (early:w<b)(split:2≤aS D w)(x:F0→Bool):
  val D x w=val D (clearInput z x) w:=by
 by_contra ne
 have paths:=gt wf x (clearInput z x) z (fun i iz=>by simp [clearInput,iz]) w ne
 have p:Relation.ReflTransGen (bk 14 D) z.val w:=dt (fun _ _ h=>h.1) paths
 have:=earlier_branch wf chain p early;omega
end
section
open Finset Surplus
structure Legal (D:aJ)(m:Nat→Mode):Prop where
 raw: ∀z:F0,m z.val=.pass
 out:m (aO 14 D)=.pass
 pass: ∀w<aO 14 D,14≤w→m w=.pass→aS D w≤1
 label: ∀w z,m w=.label z→O 14 D w={z}∧aU 14 D z.val w
 extra: ∀w,m w=.extra→2≤aS D w
theorem usual {D:aJ}{b:F0→Nat}(hb:dz 14 D b):Legal D (classify D b):=by
 classical
 constructor
 ·intro i; simp [classify,show ¬(14 ≤ i.val) by have:=i.isLt;omega]
 ·simp [classify]
 ·intro w inside gate k
  by_contra! fan
  have split:2≤aS D w:=by omega
  unfold classify at k
  rw [ite_eq_left ⟨gate,inside,split⟩] at k
  split at k <;> contradiction
 ·intro w z k
  unfold classify at k
  split at k
  ·split at k
   ·rename_i n
    have eq:Classical.choose n=z:=Mode.label.inj k
    obtain ⟨hx,ew⟩:=Classical.choose_spec n
    have hl:=hb (Classical.choose n) hx
    have one:=hl.2.1
    have chain:=hl.2.2.1
    rw [ew,eq] at one chain
    exact ⟨one,chain⟩
   ·contradiction
  ·contradiction
 ·exact fun w k=>((is_extra _ _ _).mp k).2.2.1
theorem cleared {D:aJ} (h:a9 14 D) (hD:be D) {m:Nat→Mode} (r:Legal D m)
  (p l:F0) (hp:aH p l) {w:Nat} {z:F0} (k:m w=.label z) :
  val D (clearInput z (critical p l)) w=false := by
 obtain ⟨neg,neighbors⟩:=criticalFacts p l hp
 obtain ⟨v,zv,clear⟩:=neighbors z
 let x:=clearInput z (critical p l)
 have sub (i:F0) (hi:x i=true) : critical p l i=true := by
  by_cases e:i=z <;> simp_all [x,clearInput]
 have neg' : ¬cN HG (bs v x) := by
  rintro ⟨a,b,ab,ha,hb⟩
  simp only [bs,Bool.or_eq_true,decide_eq_true_eq] at ha hb
  rcases ha with rfl|ha <;> rcases hb with rfl|hb
  ·exact bW _ ab
  ·exact clear b hb (bh ab)
  ·exact clear a ha ab
  ·exact neg ⟨a,b,ab,sub a ha,sub b hb⟩
 have pos : cN HG (bs z (bs v x)):=⟨z,v,zv,by simp [bs],by simp [bs]⟩
 have off:=(gc h.1 (bl hD) _ z w (c9 h.1 (r.label w z k).2) neg' pos).1
 cases e:val D (clearInput z (critical p l)) w
 ·rfl
 ·have lift:=el h.1 x (bs v x) (fun i hi=>by simp [bs,hi]) w e
  rw [off] at lift;contradiction
theorem sim_eq {D:aJ}(wf:aV 14 D)(m:Nat→Mode)(x:F0→Bool)
  (same:∀w<14+D.length,∀z,m w=.label z→x z=val D x w∨x z=sim D m x w):
  ∀w<14+D.length,sim D m x w=val D x w:=by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw
  by_cases rw':w<14
  ·let i:F0:=⟨w,rw'⟩
   rw [show sim D m x w=x i from sim_raw D m x i,ck D x w rw']
  ·let j:=w-14
   have eq:w=14+j:=by dsimp[j];omega
   have hj:j<D.length:=by dsimp[j];omega
   have a:=wf j hj
   have get (u:Nat)(hu:u<w):reset (m u) x (sim D m x u)=val D x u:=by
    cases k:m u with
    | pass | extra=>exact ih u hu (by omega)
    | label z=>exact (same u (by omega) z k).elim id (fun e=>e.trans (ih u hu (by omega)))
   rw [eq,sim_gate wf m x j hj,cu wf x j hj,get _ (by omega),get _ (by omega)]
theorem sim_le {D:aJ} (wf:aV 14 D) {m:Nat→Mode} (r:Legal D m) (x:F0→Bool) :
  ∀ w<14+D.length, sim D m x w=true → val D x w=true := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw on
  by_cases rw':w<14
  ·let i:F0:=⟨w,rw'⟩
   rw [show sim D m x w=x i from sim_raw D m x i] at on
   exact (ck D x w rw').trans on
  ·let j:=w-14
   have eq:w=14+j:=by dsimp[j];omega
   have hj:j<D.length:=by dsimp[j];omega
   have a:=wf j hj
   have get (u:Nat) (hu:u<w) (q:reset (m u) x (sim D m x u)=true) : val D x u=true := by
    cases k:m u with
    | pass | extra => rw [k] at q;exact ih u hu (by omega) q
    | label z => rw [k] at q;exact cf wf (u:=z) (by rw [(r.label u z k).1];simp) q
   rw [eq,sim_gate wf m x j hj] at on
   rw [eq,cu wf x j hj]
   have l:=get (aZ D j) (by omega)
   have rr:=get (aY D j) (by omega)
   cases k:bf D j <;> rw [k] at on
   ·exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp on).imp l rr)
   ·obtain ⟨lo,ro⟩:=Bool.and_eq_true_iff.mp on
    exact Bool.and_eq_true_iff.mpr ⟨l lo,rr ro⟩
theorem sim_downset {D:aJ} (h:a9 14 D) (hD:be D) {m:Nat→Mode} (r:Legal D m)
  (p l:F0) (hp:aH p l) (x:F0→Bool) (sub:∀i,x i=true→critical p l i=true) :
  ∀w<14+D.length,sim D m x w=val D x w := by
 apply sim_eq h.1
 intro w _ z k
 left
 cases e:x z with
 | true => exact (cf h.1 (u:=z) (by rw [(r.label w z k).1];simp) e).symm
 | false =>
  cases real:val D x w
  ·rfl
  ·have high:=el h.1 x (clearInput z (critical p l)) (fun i hi=>by
    have ne:i≠z:=by intro e';rw [e',e] at hi;contradiction
    simpa [clearInput,ne] using sub i hi) w real
   rw [cleared h hD r p l hp k] at high;contradiction
def merge (a:Term):List Term→Term
 | []=>a | t::rest => .gate false t (merge a rest)
theorem merge_on (a:Term)(ts:List Term)(x:F0→Bool)(y:Nat→Bool):
  (merge a ts).eval x y=true↔a.eval x y=true ∨ ∃t∈ts,t.eval x y=true:=by
 induction ts with
 | nil=>simp [merge]
 | cons t ts ih=>simp only [merge,Term.eval,dm,Bool.or_eq_true,ih,List.mem_cons];aesop
theorem merge_count (a:Term)(ts:List Term)(v:F0⊕Nat):
  (merge a ts).count v=a.count v+(ts.map (Term.count v)).sum:=by
 induction ts with
 | nil=>simp [merge]
 | cons t ts ih=>simp only [merge,Term.count,ih,List.map_cons,List.sum_cons];omega
def main (D:aJ) (m:Nat→Mode) : Term :=
 merge (pre D m (aO 14 D))
  (List.ofFn (fun j:Fin D.length=>residual (m (14+j.val)) (pre D m (14+j.val))))
theorem main_positive {D:aJ} (h:a9 14 D) (hD:be D) {m:Nat→Mode} (r:Legal D m)
  (p l:F0) (hp:aH p l) : (main D m).eval (aL p l) (sim D m (aL p l))=true := by
 let x:=aL p l
 let y:=sim D m x
 apply (merge_on _ _ _ _).mpr
 by_cases hit:∃j:Fin D.length,(residual (m (14+j.val)) (pre D m (14+j.val))).eval x y=true
 ·obtain ⟨j,hj⟩:=hit;exact Or.inr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
 left
 have same (w:Nat) (hw:w<14+D.length) (z:F0) (k:m w=.label z) :
   x z=val D x w ∨ x z=sim D m x w := by
  cases xz:x z with
  | true => exact Or.inl (cf h.1 (u:=z) (by rw [(r.label w z k).1];simp) xz).symm
  | false =>
   right
   by_cases raw':w<14
   ·rw [r.raw ⟨w,raw'⟩] at k;contradiction
   let j:Fin D.length:=⟨w-14,by omega⟩
   have eq:14+j.val=w:=by dsimp[j];omega
   cases e:sim D m x w
   ·rfl
   ·exfalso;apply hit;refine ⟨j,?_⟩
    rw [eq,k,residual,Term.erase_eval]
    have eq':clearInput z x=x:=by funext i;by_cases iz:i=z <;> simp_all [clearInput]
    rw [eq']
    exact (definition_exact h.1 m x w hw).trans e
 rw [definition_exact h.1 m x _ (by unfold aO;omega),sim_eq h.1 m x same _ (by unfold aO;omega)]
 exact (hD x).mpr (jH hp)
theorem main_negative {D:aJ} (h:a9 14 D) (hD:be D) {m:Nat→Mode} (r:Legal D m)
  (p l:F0) (hp:aH p l) :
  (main D m).eval (critical p l) (sim D m (critical p l))=false := by
 let x:=critical p l
 have matchX:=sim_downset h hD r p l hp x (fun _ hi=>hi)
 cases on:(main D m).eval x (sim D m x)
 ·rfl
 ·rcases (merge_on _ _ _ _).mp on with root|⟨t,mem,yes⟩
  ·have bound:aO 14 D<14+D.length:=by unfold aO;omega
   rw [definition_exact h.1 m x _ bound,matchX _ bound] at root
   exact ((criticalFacts p l hp).1 ((bl hD x).mp root)).elim
  ·obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
   let w:=14+j.val
   have bw:w<14+D.length:=by dsimp[w];omega
   change (residual (m w) (pre D m w)).eval x (sim D m x)=true at yes
   cases k:m w with
   | pass | extra => rw [k] at yes;contradiction
   | label z =>
    let x':=clearInput z x
    have sub (i:F0) (hi:x' i=true) : x i=true := by
     by_cases eq:i=z <;> simp_all [x',clearInput]
    have matchX':=sim_downset h hD r p l hp x' sub
    have same (u:Nat) (uw:u<w) (extra:m u=.extra) : sim D m x u=sim D m x' u := by
     rw [matchX u (by omega),matchX' u (by omega)]
     exact extra_independent h.1 (r.label w z k).2 uw (r.extra u extra) x
    rw [k,residual,Term.erase_eval] at yes
    change (pre D m w).eval x' (sim D m x)=true at yes
    rw [pre_congr h.1 m x' _ _ w bw same,definition_exact h.1 m x' w bw,matchX' w bw] at yes
    rw [cleared h hD r p l hp k] at yes;contradiction
end
section
open Finset Surplus
theorem sim_single {D:aJ}(wf:aV 14 D){m:Nat→Mode}(r:Legal D m)(z:F0):
  ∀w<14+D.length,sim D m (single z) w=val D (single z) w:=by
 apply sim_eq wf
 intro w _ u k
 left
 have v:val D (single z) w=true↔z=u:=by rw [←bD,(r.label w u k).1,mem_singleton]
 by_cases eq:u=z
 ·simpa [single,eq] using (v.mpr eq.symm).symm
 ·simp only [single,decide_eq_false eq]
  cases j:val D (single z) w
  ·rfl
  ·exact (eq (v.mp j).symm).elim
theorem Term.single_use (t:Term) (z:F0) (on:t.eval (single z) (fun _=>false)=true) :
  1≤t.count (.inl z) := by
 induction t with
 | zero | hole => contradiction
 | raw i =>
  change decide (i=z)=true at on
  have eq:=of_decide_eq_true on
  simp [Term.count,eq]
 | gate k a b i j =>
  cases k with
  | false =>
   rcases Bool.or_eq_true_iff.mp on with l|r
   ·have := i l;change 1≤a.count _+b.count _;omega
   ·have := j r;change 1≤a.count _+b.count _;omega
  | true => have := i (Bool.and_eq_true_iff.mp on).1;change 1≤a.count _+b.count _;omega
theorem saved_use {D:aJ} (h:a9 14 D) {m:Nat→Mode} (r:Legal D m)
  {w:Nat} (hw:w<14+D.length) {z:F0} (k:m w=.label z) :
  1≤(pre D m w).count (.inl z) := by
 apply Term.single_use
 have same (u:Nat) (uw:u<w) (extra:m u=.extra) : sim D m (single z) u=false := by
  rw [sim_single h.1 r z u (by omega), extra_independent h.1 (r.label w z k).2 uw (r.extra u extra) (single z)]
  have zero:clearInput z (single z)=(fun _=>false):=by funext i;by_cases eq:i=z <;> simp [clearInput,single,eq]
  rw [zero,nf h.1]
 rw [← pre_congr h.1 m (single z) (sim D m (single z)) (fun _=>false) w hw same,
  definition_exact h.1 m (single z) w hw,sim_single h.1 r z w hw,←bD,(r.label w z k).1]
 simp
def credit (D:aJ)(m:Nat→Mode)(w:Nat)(a:F0⊕Nat):Nat:=
 match m w with
 | .pass=>0
 | .label z=>if a=.inl z then uses D w-1 else 0
 | .extra=>if a=.inr w then uses D w else 0
def total (D:aJ) (m:Nat→Mode) (a:F0⊕Nat) :=
 (main D m).count a + ∑j∈range D.length,(definition (m (14+j)) (pre D m (14+j))).count a
set_option maxHeartbeats 0 in
theorem local_count {D:aJ} (h:a9 14 D) {m:Nat→Mode} (r:Legal D m)
  (j:Nat) (hj:j<D.length) (a:F0⊕Nat) :
  (residual (m (14+j)) (pre D m (14+j))).count a+
  (definition (m (14+j)) (pre D m (14+j))).count a+
  uses D (14+j)*(feed (14+j) (m (14+j)) (pre D m (14+j))).count a ≤
  (feed (aZ D j) (m (aZ D j)) (pre D m (aZ D j))).count a+
  (feed (aY D j) (m (aY D j)) (pre D m (aY D j))).count a+credit D m (14+j) a := by
 let w:=14+j
 have range':w<14+D.length:=by dsimp[w];omega
 have preSum:(pre D m w).count a=
  (feed (aZ D j) (m (aZ D j)) (pre D m (aZ D j))).count a+
  (feed (aY D j) (m (aY D j)) (pre D m (aY D j))).count a:=by
  rw [show w=14+j from rfl,pre_gate h.1 m j hj,Term.count]
 rw [←preSum]
 change (residual (m w) (pre D m w)).count a+(definition (m w) (pre D m w)).count a+
  uses D w*(feed w (m w) (pre D m w)).count a≤ (pre D m w).count a+credit D m w a
 cases k:m w with
 | pass =>
  have le:uses D w≤1:=by
   by_cases eq:w=aO 14 D
   ·have zero:=gY h.1 w (by unfold aO at eq;omega)
    simp only [uses,zero,ite_eq_left eq];decide
   ·have up:=r.pass w (by unfold aO at eq ⊢;omega) (by dsimp[w];omega) k
    simpa [uses,eq] using up
  have mult:=Nat.mul_le_mul_right ((pre D m w).count a) le
  simpa [residual,definition,feed,credit,k,Term.count] using mult
 | extra =>
  by_cases eq:a=.inr w <;> simp [residual,definition,feed,credit,k,Term.count,eq]
 | label z =>
  by_cases eq:a=.inl z
  ·have pay:=saved_use h r range' k
   subst a
   simp only [residual,definition,feed,credit,k,Term.erase_count,Term.count,ite_true,zero_add,mul_one]
   omega
  ·simp [residual,definition,feed,credit,k,Term.erase_count,Term.count,eq]
theorem count_bound {D:aJ} (h:a9 14 D) {m:Nat→Mode} (r:Legal D m) (a:F0⊕Nat) :
  total D m a ≤ (∑w∈range 14,if ∃z:F0,z.val=w ∧ a=.inl z then aS D w else 0)+
   ∑j∈range D.length,credit D m (14+j) a := by
 let f:=fun w=>(feed w (m w) (pre D m w)).count a
 have wire:=wires h f
 have init:(∑w∈range 14,aS D w*f w)=
   ∑w∈range 14,if ∃z:F0,z.val=w ∧ a=.inl z then aS D w else 0 := by
  apply sum_congr rfl
  intro w hw
  let x:F0:=⟨w,mem_range.mp hw⟩
  have er:m w=.pass:=r.raw x
  have pr:pre D m w=.raw x:=pre_raw D m x
  have iff':(∃z:F0,z.val=w ∧ a=.inl z) ↔ a=.inl x := by
   constructor
   ·rintro ⟨z,zw,eq⟩;exact eq.trans (congrArg Sum.inl (Fin.ext zw))
   ·exact fun eq=>⟨x,rfl,eq⟩
  by_cases e:a=.inl x <;> simp [f,er,pr,feed,Term.count,iff',e,x]
 rw [init] at wire
 have end':f (aO 14 D)=(pre D m (aO 14 D)).count a:=by simp [f,r.out,feed]
 rw [end'] at wire
 have walk:=Finset.sum_le_sum (s:=range D.length) (fun j hj=>local_count h r j (mem_range.mp hj) a)
 change (∑j∈range D.length,((residual (m (14+j)) (pre D m (14+j))).count a+
  (definition (m (14+j)) (pre D m (14+j))).count a+uses D (14+j)*f (14+j))) ≤
  ∑j∈range D.length,(f (aZ D j)+f (aY D j)+credit D m (14+j) a) at walk
 simp only [sum_add_distrib] at walk wire
 unfold total main
 rw [merge_count,List.map_ofFn,List.sum_ofFn]
 simp only [Function.comp_apply]
 rw [Fin.sum_univ_eq_sum_range (fun j=>(residual (m (14+j)) (pre D m (14+j))).count a)]
 omega
end
section
open Finset Surplus
def cap (D:aJ)(b:F0→Nat)(z:F0):Nat:=
 if z∈aW 14 D then aS D (b z) else aS D z.val
theorem classified_label {D:aJ}{b:F0→Nat}{w:Nat}{z:F0}(k:classify D b w=.label z):
  z∈aW 14 D∧b z=w∧w<aO 14 D:=by
 classical
 unfold classify at k
 split at k
 ·rename_i inner
  split at k
  ·rename_i n
   have eq:Classical.choose n=z:=Mode.label.inj k
   obtain ⟨hx,ew⟩:=Classical.choose_spec n
   simpa [eq] using (show Classical.choose n∈aW 14 D∧b (Classical.choose n)=w∧w<aO 14 D
    from ⟨hx,ew,inner.2.1⟩)
  ·contradiction
 ·contradiction
theorem single_sum_le (n i c:Nat) (f:Nat→Nat)
  (lim:∀j<n, f j ≤ if j=i then c else 0) : (∑j∈range n,f j)≤c := by
 have le:=sum_le_sum (s:=range n) (fun j hj=>lim j (mem_range.mp hj))
 refine le.trans ?_
 by_cases inside:i<n <;> simp [inside]
theorem hole_cap {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) (w:Nat) :
  total D (classify D b) (.inr w)≤aS D w := by
 have bound:=count_bound h (usual hb) (.inr w)
 simp only [Sum.inr_ne_inl,and_false,exists_false,ite_false,sum_const_zero,zero_add] at bound
 refine bound.trans (single_sum_le D.length (w-14) (aS D w) _ ?_)
 intro j hj
 unfold credit
 cases k:classify D b (14+j) with
 | pass => simp
 | label z => simp
 | extra =>
  have inner:=((is_extra _ _ _).mp k).2.1
  by_cases same:w=14+j
  ·have ix:j=w-14:=by omega
   have no:14+j≠aO 14 D:=by omega
   simp [same,uses,no]
  ·simp [same]
set_option maxHeartbeats 0 in
theorem raw_cap {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) (z:F0) :
  total D (classify D b) (.inl z)≤cap D b z := by
 have bound:=count_bound h (usual hb) (.inl z)
 have raw:(∑w∈range 14,if ∃u:F0,u.val=w ∧ (Sum.inl z:F0⊕Nat)=.inl u then aS D w else 0)=
   aS D z.val := by simp [z.isLt]
 rw [raw] at bound
 by_cases named:z∈aW 14 D
 ·simp only [cap,ite_eq_left named]
  have spec:=hb z named
  by_cases isRaw:b z=z.val
  ·have empty (j:Nat) : credit D (classify D b) (14+j) (.inl z)=0 := by
    unfold credit
    cases k:classify D b (14+j) with
    | pass | extra => rfl
    | label y =>
     by_cases zy:z=y
     ·have eq: b z=14+j:=by simpa [←zy] using (classified_label k).2.1
      have := z.isLt
      omega
     ·simp [zy]
   simpa only [empty,sum_const_zero,add_zero,isRaw] using bound
  ·have unit:aS D z.val=1:=by
    rcases cH spec.2.2.1 with eq|⟨_,step,_⟩
    ·exact (isRaw eq.symm).elim
    ·exact step.2
   have lim:=single_sum_le D.length (b z-14) (aS D (b z)-1)
    (fun j=>credit D (classify D b) (14+j) (.inl z)) (by
     intro j _
     unfold credit
     cases k:classify D b (14+j) with
     | pass | extra => simp
     | label y =>
      by_cases zy:z=y
      ·have e:=classified_label k
       have eq:b z=14+j:=by simpa [←zy] using e.2.1
       have non:14+j≠aO 14 D:=ne_of_lt e.2.2
       simp [zy,e.2.1,uses,non]
      ·simp [zy])
   rw [unit] at bound
   have fan:=spec.1
   omega
 ·simp only [cap,ite_eq_right named]
  have nil (j:Nat) : credit D (classify D b) (14+j) (.inl z)=0 := by
   unfold credit
   cases k:classify D b (14+j) with
   | pass | extra => rfl
   | label y =>
    have ne:z≠y:=fun e=>named (e ▸ (classified_label k).1)
    simp [ne]
  simpa only [nil,sum_const_zero,add_zero] using bound
end
section
open Finset Surplus
def Term.Occ:Term→Type
 | .zero=>Empty | .raw _ | .hole _=>Unit
 | .gate _ l r=>l.Occ ⊕ r.Occ
noncomputable instance (t:Term):Fintype t.Occ:=by
 induction t with
 | zero=>exact inferInstanceAs (Fintype Empty)
 | raw | hole=>exact inferInstanceAs (Fintype Unit)
 | gate _ l r il ir=>exact inferInstanceAs (Fintype (l.Occ ⊕ r.Occ))
def Term.tag:(t:Term)→t.Occ→F0⊕Nat
 | .zero,i=>nomatch i
 | .raw z,_ => .inl z | .hole w,_ => .inr w
 | .gate _ l r,i=>Sum.elim l.tag r.tag i
def Term.mask (b:Bool)(x:F0→Bool)(y:Nat→Bool):(t:Term)→t.Occ→Bool
 | .zero,i=>nomatch i
 | .raw z,_=>x z==b | .hole w,_=>y w==b
 | .gate k l r,.inl i=>l.mask b x y i && ((b != k) || (r.eval x y==b))
 | .gate k l r,.inr i=>r.mask b x y i && (l.eval x y==k)
theorem Term.supports (t:Term)(b:Bool)(x:F0→Bool)(y:Nat→Bool)(i:t.Occ)
  (yes:t.mask b x y i=true):Sum.elim x y (t.tag i)=b:=by
 induction t with
 | zero=>exact nomatch i
 | raw _ | hole _=>exact beq_iff_eq.mp yes
 | gate k l r il ir =>
  cases i with
  | inl i=>exact il i (Bool.and_eq_true_iff.mp yes).1
  | inr i=>exact ir i (Bool.and_eq_true_iff.mp yes).1
theorem Term.interval (t:Term)(x x':F0→Bool)(y y':Nat→Bool):
  (∑ i:t.Occ,if t.mask true x y i && t.mask false x' y' i then 1 else 0)=
  (if t.eval x y && !t.eval x' y' then 1 else 0:Nat):=by
 induction t with
 | zero =>
  exact Finset.sum_empty
 | raw z =>
  change (∑_:Unit,(if ((x z==true) && (x' z==false)) then 1 else 0:Nat))=_
  cases e:x z <;> cases f:x' z <;> simp [Term.eval,e,f]
 | hole z =>
  change (∑_:Unit,(if ((y z==true) && (y' z==false)) then 1 else 0:Nat))=_
  cases e:y z <;> cases f:y' z <;> simp [Term.eval,e,f]
 | gate k l r il ir =>
  change (∑i:l.Occ⊕r.Occ,if (Term.gate k l r).mask true x y i && (Term.gate k l r).mask false x' y' i then 1 else 0)=_
  rw [Fintype.sum_sum_type]
  cases k <;> cases a:l.eval x y <;> cases b:l.eval x' y' <;>
   cases c:r.eval x y <;> cases d:r.eval x' y' <;>
   simp_all [Term.mask,Term.eval,dm]
theorem Term.tag_count (t:Term)(v:F0⊕Nat):
  (∑i:t.Occ,if t.tag i=v then 1 else 0)=t.count v:=by
 induction t with
 | zero=>exact Finset.sum_empty
 | raw z=>change (∑_:Unit,if Sum.inl z=v then 1 else 0)=_;simp [Term.count,eq_comm]
 | hole w=>change (∑_:Unit,if Sum.inr w=v then 1 else 0)=_;simp [Term.count,eq_comm]
 | gate k l r il ir =>
  change (∑i:l.Occ⊕r.Occ,if (Term.gate k l r).tag i=v then 1 else 0)=_
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (·+·) il ir
def block (D:aJ) (m:Nat→Mode) (j:Nat) : Term :=
 if j<D.length then definition (m (14+j)) (pre D m (14+j)) else main D m
def table (D:aJ)(m:Nat→Mode)(x:F0→Bool)(j:Nat):Bool:=
 (block D m j).eval x (sim D m x)
theorem block_extra {D:aJ} (h:a9 14 D) (m:Nat→Mode) (x:F0→Bool) (j:Nat) (hj:j<D.length)
  (k:m (14+j)=.extra) : table D m x j=sim D m x (14+j) := by
 simpa [table,block,hj,k,definition] using (definition_exact h.1 m x (14+j) (by omega))
theorem blocks_count (D:aJ) (m:Nat→Mode) (v:F0⊕Nat) :
  (∑j∈range (D.length+1),(block D m j).count v)=total D m v := by
 rw [Finset.sum_range_succ]
 have eq:(∑j∈range D.length,(block D m j).count v)=
  ∑j∈range D.length,(definition (m (14+j)) (pre D m (14+j))).count v :=
  sum_congr rfl (fun j hj=>by rw [block,ite_eq_left (mem_range.mp hj)])
 rw [eq];simp [block,total,add_comm]
end
section
open Finset Surplus
theorem Term.tag_pos (t:Term)(i:t.Occ):0<t.count (t.tag i):=by
 induction t with
 | zero=>exact nomatch i
 | raw | hole=>simp [Term.count,Term.tag]
 | gate k l r il ir =>
  cases i with
  | inl i=>have:=il i;change 0<l.count (l.tag i)+r.count (l.tag i);omega
  | inr i=>have:=ir i;change 0<l.count (r.tag i)+r.count (r.tag i);omega
theorem pre_scope {D:aJ} (wf:aV 14 D) (m:Nat→Mode) (a:Nat) :
  ∀w<14+D.length, (pre D m w).count (.inr a)>0 → a<w ∧ m a=.extra := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw pos
  by_cases raw':w<14
  ·let i:F0:=⟨w,raw'⟩
   rw [show pre D m w=.raw i from pre_raw D m i] at pos
   simp [Term.count] at pos
  ·let j:=w-14
   have eq:w=14+j:=by dsimp[j];omega
   have hj:j<D.length:=by dsimp[j];omega
   have ar:=wf j hj
   have sub (u:Nat) (uw:u<w) (on:(feed u (m u) (pre D m u)).count (.inr a)>0) : a<w ∧ m a=.extra := by
    cases k:m u with
    | pass =>
     rw [k] at on
     have e:=ih u uw (by omega) on
     exact ⟨by omega,e.2⟩
    | label _ => simp [k,feed,Term.count] at on
    | extra =>
     by_cases eq:a=u
     ·simpa [eq] using (show u<w ∧ m u=.extra from ⟨uw,k⟩)
     ·simp [k,feed,Term.count,eq] at on
   rw [eq,pre_gate wf m j hj,Term.count] at pos
   by_cases left:(feed (aZ D j) (m (aZ D j)) (pre D m (aZ D j))).count (.inr a)>0
   ·exact sub _ (by omega) left
   ·exact sub (aY D j) (by omega) (by omega)
set_option maxHeartbeats 0 in
theorem block_scope {D:aJ} (h:a9 14 D) {m:Nat→Mode} (r:Legal D m) {j w:Nat}
  (hj:j≤D.length) (pos:(block D m j).count (.inr w)>0) :
  ∃ k<j,w=14+k ∧ m w=.extra := by
 have lift (u:Nat) (hu:u<14+D.length) (on:(pre D m u).count (.inr w)>0) :
   w<u ∧ 14≤w ∧ m w=.extra := by
  have pair:=pre_scope h.1 m w u hu on
  have ge:14≤w:=by
   by_contra! rw'
   have er:=r.raw ⟨w,rw'⟩
   change m w=.pass at er
   rw [er] at pair;exact Mode.noConfusion pair.2
  exact ⟨pair.1,ge,pair.2⟩
 by_cases inner:j<D.length
 ·rw [block,ite_eq_left inner] at pos
  cases k:m (14+j) with
  | pass | label _ => simp [k,definition,Term.count] at pos
  | extra =>
   rw [k] at pos
   obtain ⟨a,b,c⟩:=lift (14+j) (by omega) pos
   exact ⟨w-14,by omega,by omega,c⟩
 ·have last:j=D.length:=by omega
  rw [block,ite_eq_right inner,main,merge_count,List.map_ofFn,List.sum_ofFn] at pos
  simp only [Function.comp_apply] at pos
  by_cases root:0<(pre D m (aO 14 D)).count (.inr w)
  ·obtain ⟨a,b,c⟩:=lift (aO 14 D) (by unfold aO;omega) root
   exact ⟨w-14,by unfold aO at a;omega,by omega,c⟩
  ·have one:∃i:Fin D.length,0<(residual (m (14+i.val)) (pre D m (14+i.val))).count (.inr w) := by
    by_contra! all
    simp only [Nat.le_zero] at all
    simp [all] at pos
    omega
   obtain ⟨i,ii⟩:=one
   cases k:m (14+i.val) with
   | pass | extra => simp [k,residual,Term.count] at ii
   | label z =>
    simp only [k,residual,Term.erase_count,reduceCtorEq,ite_false] at ii
    obtain ⟨a,b,c⟩:=lift (14+i.val) (by have:=i.isLt;omega) ii
    exact ⟨w-14,by have:=i.isLt;omega,by omega,c⟩
def Slot (D:aJ)(m:Nat→Mode):=(j:Fin (D.length+1)) × (block D m j.val).Occ
noncomputable instance (D:aJ)(m:Nat→Mode):Fintype (Slot D m):=
 inferInstanceAs (Fintype ((j:Fin (D.length+1)) × (block D m j.val).Occ))
def Slot.tag {D:aJ}{m:Nat→Mode}(s:Slot D m):=(block D m s.1.val).tag s.2
def Slot.mask {D:aJ}{m:Nat→Mode}(s:Slot D m)(b:Bool)(x:F0→Bool):=
 (block D m s.1.val).mask b x (sim D m x) s.2
theorem slot_count (D:aJ)(m:Nat→Mode)(v:F0⊕Nat):
  (∑s:Slot D m,if s.tag=v then 1 else 0)=total D m v:=by
 change (∑s:(j:Fin (D.length+1)) × (block D m j.val).Occ,if (block D m s.1.val).tag s.2=v then 1 else 0)=_
 rw [Fintype.sum_sigma' (fun (j:Fin (D.length+1))(i:(block D m j.val).Occ)=>if (block D m j.val).tag i=v then 1 else 0)]
 simp only [Term.tag_count]
 rw [Fin.sum_univ_eq_sum_range (fun j=>(block D m j).count v),blocks_count]
theorem ineligible_cap {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b)
  {v:F0} (un:v∉aW 14 D) : total D (classify D b) (.inl v)≤1 := by
 have bound:=raw_cap h hb v
 rw [cap,ite_eq_right un] at bound
 have small:aS D v.val≤1:=by
  by_contra! split
  apply un
  exact gq.mpr ⟨v.val,by omega,by rw [du];simp⟩
 omega
set_option maxHeartbeats 0 in
theorem all_critical_cover (t:F0): ∃p l:F0,aH p l∧critical p l t=true:=by
 have data:∀t:F0,∃p l:F0,aQ p l=true∧critical p l t=true:=by decide +kernel
 simpa only [aK] using data t
end
section
open Finset Surplus
abbrev Reader (f:Nat):=Fin f ⊕ Fin (f-2)
def sourceVersion {f:Nat}:Reader f→Nat
 | .inl i=>min i.val (f-2)
 | .inr j=>j.val
def port {f:Nat}:Reader f→Fin 2
 | .inl i=>if i.val≤f-2 then 0 else 1
 | .inr _=>1
theorem reader_injective (f:Nat):Function.Injective (fun u:Reader f=>(sourceVersion u,port u)):=by
 intro a b eq
 have ver:=congrArg Prod.fst eq
 have side:=congrArg Prod.snd eq
 cases a with
 | inl i =>
  cases b with
  | inl j =>
   dsimp [sourceVersion,port] at ver side
   congr 1;apply Fin.ext
   have:=i.isLt;have:=j.isLt
   split at side <;> split at side <;> simp_all <;> omega
  | inr j =>
   dsimp [sourceVersion,port] at ver side
   have:=j.isLt
   split at side <;> simp_all <;> omega
 | inr i =>
  cases b with
  | inl j =>
   dsimp [sourceVersion,port] at ver side
   have:=i.isLt
   split at side <;> simp_all <;> omega
  | inr j=>exact congrArg Sum.inr (Fin.ext ver)
def tickets (D:aJ)(b:F0→Nat):Finset P0:=cq 14 D \ dD 14 D b
theorem ticket_count {D:aJ}(h:a9 14 D)(sz:D.length=27){b:F0→Nat}(hb:dz 14 D b):
  (tickets D b).card=(aN 14 D).card:=by
 have sub:dD 14 D b⊆cq 14 D:=fun _ i=>(Finset.mem_filter.mp (gL h.1 b (cX hb) i)).1
 have eq:=card_sdiff_add_card_eq_card sub
 rw [kH b (cX hb),jR] at eq
 have:=jm h;have:=db 14 D
 unfold tickets;omega
theorem empty_tickets {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b):
  ((tickets D b).filter (fun t=>¬(O 14 D t.1).Nonempty)).card=bu 14 D:=by
 have eq:(tickets D b).filter (fun t=>¬(O 14 D t.1).Nonempty)=
   (cq 14 D).filter (fun t=>¬(O 14 D t.1).Nonempty):=by
  ext t
  simp only [tickets,mem_filter,mem_sdiff]
  constructor
  ·exact fun h=>⟨h.1.1,h.2⟩
  ·rintro ⟨mem,empty⟩
   exact ⟨⟨mem,fun named=>empty (mem_filter.mp (gL h.1 b (cX hb) named)).2⟩,empty⟩
 rw [eq]
 exact iZ 14 D (fun w=>¬(O 14 D w).Nonempty)
theorem ticket_iff (D:aJ)(b:F0→Nat)(w d:Nat):
  (⟨w,d⟩:P0)∈tickets D b↔w<aO 14 D∧d+1<aS D w∧(d≠0 ∨ ¬Named D b w):=by
 classical
 have named:(⟨w,d⟩:P0)∈dD 14 D b↔d=0∧Named D b w:=by
  simp only [dD,mem_image]
  constructor
  ·rintro ⟨z,hz,eq⟩
   have ew:=congrArg Sigma.fst eq
   have ed:=congrArg (fun t:P0=>t.2) eq
   exact ⟨ed.symm,z,hz,ew⟩
  ·rintro ⟨rfl,z,hz,zw⟩
   exact ⟨z,hz,by rw [zw]⟩
 rw [tickets,mem_sdiff,dh,named]
 change (w∈range (aO 14 D)∧d+1<aS D w) ∧ ¬(d=0∧Named D b w)↔_
 rw [mem_range];tauto
theorem ticket_nonraw {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(w d:Nat)
  (ht:(⟨w,d⟩:P0)∈tickets D b)(non:¬Named D b w):
  Residual D b w:=by
 have ⟨inside,fan,_⟩:=(ticket_iff _ _ _ _).mp ht
 have split:2≤aS D w:=by omega
 refine ⟨?_,inside,split,non⟩
 by_contra! raw
 let x:F0:=⟨w,raw⟩
 have ox:x∈O 14 D w:=by change x∈O 14 D x.val;rw [du];simp
 have hx:x∈aW 14 D:=gq.mpr ⟨w,split,ox⟩
 have spec:=hb x hx
 have lo:=bV h.1 (fun _ _ pair=>pair.1) spec.2.2.1
 have hi:=spec.2.2.2 w split ox
 exact non ⟨x,hx,Nat.le_antisymm hi lo⟩
end
section
open Finset Surplus
abbrev Producer:=F0⊕Nat
def fuel (D:aJ)(b:F0→Nat):Producer→Nat
 | .inl z=>cap D b z | .inr w=>aS D w
def wire (D:aJ)(b:F0→Nat):Producer→Nat
 | .inl z=>if z∈aW 14 D then b z else z.val | .inr w=>w
def stage:Producer→Nat
 | .inl z=>z.val | .inr w=>w
def signal (D:aJ)(m:Nat→Mode)(x:F0→Bool):Producer→Bool:=
 Sum.elim x (sim D m x)
abbrev Ticket (D:aJ)(b:F0→Nat):={t:P0 // t∈tickets D b}
noncomputable def producer (D:aJ)(b:F0→Nat)(w:Nat):Producer:=
 open Classical in if n:Named D b w then .inl (Classical.choose n) else .inr w
theorem producer_wire (D:aJ)(b:F0→Nat)(w:Nat):
  wire D b (producer D b w)=w:=by
 classical
 unfold producer
 split
 ·rename_i n
  obtain ⟨mem,eq⟩:=Classical.choose_spec n
  simp [wire,mem,eq]
 ·rfl
theorem fuel_wire (D:aJ)(b:F0→Nat)(p:Producer):fuel D b p=aS D (wire D b p):=by
 cases p with
 | inr=>rfl
 | inl z=>by_cases named:z∈aW 14 D <;> simp [fuel,cap,wire,named]
noncomputable def fiber (D:aJ)(b:F0→Nat)(p:Producer):Finset (Slot D (classify D b)):=
 univ.filter (fun s=>s.tag=p)
theorem fiber_card (D:aJ)(b:F0→Nat)(p:Producer):
  (fiber D b p).card=total D (classify D b) p:=by rw [fiber,card_filter,slot_count]
theorem fuel_cap {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(p:Producer):
  (fiber D b p).card≤fuel D b p:=by
 rw [fiber_card]
 cases p with
 | inl z=>exact raw_cap h hb z
 | inr w=>exact hole_cap h hb w
noncomputable def rankIn (D:aJ)(b:F0→Nat)(p:Producer)(s:Slot D (classify D b))
  (e:s.tag=p):Nat:=
 (Fintype.equivFin (fiber D b p) ⟨s,mem_filter.mpr ⟨mem_univ _,e⟩⟩).val
theorem rank_small {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)
  (p:Producer)(s:Slot D (classify D b))(e:s.tag=p):rankIn D b p s e<fuel D b p:=by
 have st:=(Fintype.equivFin (fiber D b p) ⟨s,mem_filter.mpr ⟨mem_univ _,e⟩⟩).isLt
 exact lt_of_lt_of_le st (by simpa only [Fintype.card_coe] using fuel_cap h hb p)
theorem rank_injective {D:aJ}{b:F0→Nat}(p:Producer){s t:Slot D (classify D b)}
  (a:s.tag=p)(c:t.tag=p)(eq:rankIn D b p s a=rankIn D b p t c):s=t:=by
 exact congrArg Subtype.val ((Fintype.equivFin (fiber D b p)).injective (Fin.ext eq))
inductive PSlot (D:aJ)(b:F0→Nat) where
 | original (s:Slot D (classify D b))
 | identity (t:Ticket D b)(deeper:0<t.val.2)
noncomputable def PSlot.produces {D:aJ}{b:F0→Nat}:PSlot D b→Producer
 | .original s=>s.tag
 | .identity t _=>producer D b t.val.1
noncomputable def PSlot.reader {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)
  (s:PSlot D b):Reader (fuel D b s.produces):=
 match s with
 | .original u => .inl ⟨rankIn D b u.tag u rfl,rank_small h hb u.tag u rfl⟩
 | .identity t deeper => .inr ⟨t.val.2-1,by
   have ht:=(ticket_iff D b t.val.1 t.val.2).mp t.property
   change t.val.2-1<fuel D b (producer D b t.val.1)-2
   rw [fuel_wire,producer_wire];omega⟩
noncomputable def PSlot.token {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(s:PSlot D b):
  Producer×Nat:=(s.produces,sourceVersion (s.reader h hb))
set_option maxHeartbeats 0 in
theorem PSlot.reader_inj {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b)
  {s t:PSlot D b} (ep:s.produces=t.produces)
  (er:HEq (s.reader h hb) (t.reader h hb)) : s=t := by
 cases s with
 | original s =>
  cases t with
  | original t =>
   change s.tag=t.tag at ep
   have ranks:rankIn D b s.tag s rfl=rankIn D b t.tag t rfl := by
    let f:{p:Producer}→Reader (fuel D b p)→Nat:=fun {p} u=>u.elim Fin.val Fin.val
    have congr {p q:Producer} (eq:p=q) (u:Reader (fuel D b p)) (v:Reader (fuel D b q))
      (match':HEq u v) : f (p:=p) u=f (p:=q) v := by
     subst q;rw [eq_of_heq match']
    exact congr ep _ _ er
   have transport (p q:Producer) (pq:p=q) (e:s.tag=p) : rankIn D b p s e=rankIn D b q s (e.trans pq) := by subst q;rfl
   have norm:rankIn D b t.tag s ep=rankIn D b s.tag s rfl:=(transport s.tag t.tag ep rfl).symm
   exact congrArg PSlot.original (rank_injective t.tag ep rfl (norm.trans ranks))
  | identity t ta =>
   have mixed {p q:Producer} (eq:p=q) (i:Fin (fuel D b p)) (j:Fin (fuel D b q-2)) :
     ¬HEq (Sum.inl i:Reader (fuel D b p)) (Sum.inr j:Reader (fuel D b q)) := by
    subst q;intro e;cases eq_of_heq e
   exact (mixed ep _ _ er).elim
 | identity s sa =>
  cases t with
  | original t =>
   have mixed {p q:Producer} (eq:p=q) (i:Fin (fuel D b p)) (j:Fin (fuel D b q-2)) :
     ¬HEq (Sum.inl i:Reader (fuel D b p)) (Sum.inr j:Reader (fuel D b q)) := by
    subst q;intro e;cases eq_of_heq e
   exact (mixed ep.symm _ _ er.symm).elim
  | identity t ta =>
   have wireEq:=congrArg (wire D b) ep
   change wire D b (producer D b s.val.1)=wire D b (producer D b t.val.1) at wireEq
   rw [producer_wire,producer_wire] at wireEq
   have index {p q:Producer} (eq:p=q) (i:Fin (fuel D b p-2)) (j:Fin (fuel D b q-2))
     (match':HEq (Sum.inr i:Reader (fuel D b p)) (Sum.inr j:Reader (fuel D b q))) :
     i.val=j.val:=by subst q;exact congrArg Fin.val (Sum.inr.inj (eq_of_heq match'))
   have ix:s.val.2-1=t.val.2-1:=index ep _ _ er
   have same:s=t:=Subtype.ext (Sigma.ext wireEq (heq_of_eq (by omega)))
   subst t;rfl
theorem PSlot.two_ports {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b):
  Function.Injective (fun s:PSlot D b=>(s.token h hb,port (s.reader h hb))):=by
 intro s t e
 have tags:=congrArg (fun u:(Producer×Nat)×Fin 2=>u.1.1) e
 have vers:=congrArg (fun u:(Producer×Nat)×Fin 2=>u.1.2) e
 have slots:=congrArg Prod.snd e
 have local' {p q:Producer}(eq:p=q)(a:Reader (fuel D b p))(c:Reader (fuel D b q))
   (ver:sourceVersion a=sourceVersion c)(prt:port a=port c):HEq a c:=by
  subst q;exact heq_of_eq (reader_injective _ (Prod.ext ver prt))
 exact PSlot.reader_inj h hb tags (local' tags _ _ vers slots)
noncomputable def PSlot.mask {D:aJ}{b:F0→Nat}(s:PSlot D b)(bit:Bool)(x:F0→Bool):Bool:=
 match s with
 | .original u=>u.mask bit x
 | .identity t _=>signal D (classify D b) x (producer D b t.val.1)==bit
theorem PSlot.supports {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(s:PSlot D b)
  (bit:Bool)(x:F0→Bool)(on:s.mask bit x=true):
  signal D (classify D b) x (s.token h hb).1=bit:=by
 cases s with
 | original s=>exact Term.supports _ bit x _ _ on
 | identity t deeper=>exact beq_iff_eq.mp on
end
section
open Finset Surplus
theorem named_producer {D:aJ}{b:F0→Nat}(hb:dz 14 D b)(z:F0)(hz:z∈aW 14 D):
  producer D b (b z)=.inl z:=by
 classical
 have n:Named D b (b z):=⟨z,hz,rfl⟩
 unfold producer;rw [dite_eq_left n]
 obtain ⟨u,eu⟩:=Classical.choose_spec n
 have e:Classical.choose n=z:=by
  have one:=(hb (Classical.choose n) u).2.1
  rw [eu,(hb z hz).2.1] at one
  exact sJ one.symm
 rw [e]
theorem residual_producer {D:aJ}{b:F0→Nat}{w:Nat}(hw:Residual D b w):
  producer D b w=.inr w:=by simp [producer,hw.2.2.2]
def usable (D:aJ)(b:F0→Nat):Producer→Prop
 | .inl _=>True | .inr w=>Residual D b w
theorem PSlot.usable {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b)
  (s:PSlot D b) : usable D b s.produces := by
 cases s with
 | original s =>
  change Fano.Holes.usable D b s.tag
  cases e:s.tag with
  | inl z=>trivial
  | inr w=>
   obtain ⟨_,_,_,md⟩:=block_scope h (usual hb) (by have:=s.1.isLt;omega : s.1.val≤D.length)
    (show (block D _ s.1.val).count (.inr w)>0 from e ▸ Term.tag_pos _ s.2)
   exact (is_extra _ _ _).mp md
 | identity t d =>
  change Fano.Holes.usable D b (producer D b t.val.1)
  classical
  unfold producer
  split
  ·trivial
  ·rename_i no;exact ticket_nonraw h hb t.val.1 t.val.2 t.property no
theorem small_ineligible {D:aJ}{b:F0→Nat}{z:F0}(un:z∉aW 14 D):
  fuel D b (.inl z)≤1:=by
 simp only [fuel,cap,ite_eq_right un]
 by_contra! big;exact un (gq.mpr ⟨z.val,by omega,by rw [du];simp⟩)
theorem ticket_source {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)
  (p:Producer)(ok:usable D b p)(d:Nat)(small:d≤fuel D b p-2)
  (real:0<d ∨ ∃w,p=.inr w):
  (⟨wire D b p,d⟩:P0)∈tickets D b∧producer D b (wire D b p)=p:=by
 cases p with
 | inl z =>
  have pos:0<d:=by simpa using real
  have named:z∈aW 14 D:=by
   by_contra un; have:=small_ineligible (b:=b) un;omega
  have fan:2≤aS D (b z):=(hb z named).1
  have inner:b z<aO 14 D:=by
   have lt:=ew h.1 (show 1≤aS D (b z) by omega);unfold aO;omega
  have eq:wire D b (.inl z)=b z:=by simp [wire,named]
  rw [fuel_wire,eq] at small
  rw [eq];exact ⟨(ticket_iff _ _ _ _).mpr ⟨inner,by omega,Or.inl (by omega)⟩,named_producer hb z named⟩
 | inr w =>
  change Residual D b w at ok
  change d≤aS D w-2 at small
  change (⟨w,d⟩:P0)∈tickets D b∧_
  exact ⟨(ticket_iff _ _ _ _).mpr ⟨ok.2.1,by have:=ok.2.2.1;omega,Or.inr ok.2.2.2⟩,residual_producer ok⟩
def before (a b:Nat×Nat):=a.1<b.1∨(a.1=b.1∧a.2<b.2)
noncomputable def ticketKey {D:aJ}{b:F0→Nat}(t:Ticket D b):Nat×Nat:=
 (stage (producer D b t.val.1),t.val.2)
noncomputable def PSlot.owner {D:aJ}{b:F0→Nat}:PSlot D b→Nat×Nat
 | .original s=>(14+s.1.val,0)
 | .identity t _=>ticketKey t
theorem PSlot.feature_input {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b)
  (s:PSlot D b) : (∃z:F0,s.token h hb=(.inl z,0)) ∨
  ∃t:Ticket D b,s.token h hb=(producer D b t.val.1,t.val.2) ∧ before (ticketKey t) s.owner := by
 let p:=s.produces
 let d:=sourceVersion (s.reader h hb)
 change (∃z:F0,(p,d)=(.inl z,0)) ∨ _
 by_cases raw:∃z:F0,(p,d)=(.inl z,0)
 ·exact Or.inl raw
 right
 have usable':=s.usable h hb
 have bound:d≤fuel D b p-2:=by
  dsimp only [d,p]
  generalize s.reader h hb=rd
  cases rd with
  | inl i => exact min_le_right _ _
  | inr j=>exact j.isLt.le
 have proper:0<d ∨ ∃w,p=.inr w:=by
  cases pt:p with
  | inl z => left;by_contra! no;exact raw ⟨z,by rw [pt,show d=0 by omega]⟩
  | inr w => exact Or.inr ⟨w,rfl⟩
 obtain ⟨mem,key⟩:=ticket_source h hb p usable' d bound proper
 let t:Ticket D b:=⟨⟨wire D b p,d⟩,mem⟩
 refine ⟨t,?_,?_⟩
 ·change (p,d)=(producer D b (wire D b p),d);rw [key]
 ·change before (stage (producer D b (wire D b p)),d) s.owner
  rw [key]
  cases s with
  | original s =>
   left
   change stage s.tag<14+s.1.val
   cases e:s.tag with
   | inl z => change z.val<14+s.1.val;have:=z.isLt;omega
   | inr w =>
    have pos:0<(block D (classify D b) s.1.val).count (.inr w):=e ▸ Term.tag_pos _ s.2
    obtain ⟨k,kj,eq,_⟩:=block_scope h (usual hb) (by have:=s.1.isLt;omega : s.1.val≤D.length) pos
    change w<14+s.1.val;omega
  | identity u pos =>
   right;refine ⟨rfl,?_⟩
   change u.val.2-1<u.val.2;omega
theorem ticketKey_inj {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) :
  Function.Injective (ticketKey (D:=D) (b:=b)) := by
 intro a c eq
 have st:=congrArg Prod.fst eq
 have depth:=congrArg Prod.snd eq
 change stage (producer D b a.val.1)=stage (producer D b c.val.1) at st
 have dec (t:Ticket D b) (w:Nat) (e:producer D b t.val.1=.inr w) : 14≤w := by
  by_cases named:Named D b t.val.1
  ·simp [producer,named] at e
  ·have real:=ticket_nonraw h hb _ _ t.property named
   simp [producer,named] at e
   exact e ▸ real.1
 have same:producer D b a.val.1=producer D b c.val.1:=by
  cases x:producer D b a.val.1 <;> cases y:producer D b c.val.1 <;> rw [x,y] at st
  case inl.inl u v => exact congrArg Sum.inl (Fin.ext st)
  case inr.inr u v => exact congrArg Sum.inr st
  case inl.inr u v => have:=dec c v y;have:=u.isLt;change u.val=v at st;omega
  case inr.inl u v => have:=dec a u x;have:=v.isLt;change u=v.val at st;omega
 have we:=congrArg (wire D b) same;rw [producer_wire,producer_wire] at we
 exact Subtype.ext (Sigma.ext we (heq_of_eq depth))
end
section
open Finset Surplus
inductive PNode (D:aJ)(b:F0→Nat) where
 | output
 | produced (j:Fin D.length)(k:classify D b (14+j.val)=.extra)
 | copied (t:Ticket D b)(pos:0<t.val.2)
noncomputable def PNode.key {D:aJ}{b:F0→Nat}:PNode D b→Nat×Nat
 | .output=>(14+D.length,0)
 | .produced j _=>(14+j.val,0)
 | .copied t _=>ticketKey t
def PNode.Occ {D:aJ}{b:F0→Nat}:PNode D b→Type
 | .output=>(block D (classify D b) D.length).Occ
 | .produced j _=>(block D (classify D b) j.val).Occ
 | .copied _ _=>Unit
noncomputable instance {D:aJ}{b:F0→Nat}(n:PNode D b):Fintype n.Occ:=by
 cases n with
 | output=>exact inferInstanceAs (Fintype (block D (classify D b) D.length).Occ)
 | produced j _=>exact inferInstanceAs (Fintype (block D (classify D b) j.val).Occ)
 | copied _ _=>exact inferInstanceAs (Fintype Unit)
def PNode.lift {D:aJ}{b:F0→Nat}:(n:PNode D b)→n.Occ→PSlot D b
 | .output,i => .original ⟨⟨D.length,by omega⟩,i⟩
 | .produced j _,i => .original ⟨⟨j.val,by have:=j.isLt;omega⟩,i⟩
 | .copied t pos,_=> .identity t pos
noncomputable def PNode.value {D:aJ}{b:F0→Nat}(n:PNode D b)(x:F0→Bool):Bool:=
 match n with
 | .output=>table D (classify D b) x D.length
 | .produced j _=>sim D (classify D b) x (14+j.val)
 | .copied t _=>signal D (classify D b) x (producer D b t.val.1)
theorem PNode.ownership {D:aJ}{b:F0→Nat}(n:PNode D b)(i:n.Occ):(n.lift i).owner=n.key:=by
 cases n <;> rfl
theorem PNode.cover {D:aJ} (h:a9 14 D) {b:F0→Nat} (n:PNode D b) (a c:F0→Bool) :
  (∑i:n.Occ,if (n.lift i).mask true a && (n.lift i).mask false c then 1 else 0)=
  (if n.value a && !n.value c then 1 else 0 : Nat) := by
 cases n with
 | output => exact Term.interval _ _ _ _ _
 | produced j k =>
  have base:=Term.interval (block D (classify D b) j.val) a c (sim D (classify D b) a) (sim D (classify D b) c)
  change _=(if table D (classify D b) a j.val && !table D (classify D b) c j.val then 1 else 0) at base
  rw [block_extra h _ a j.val j.isLt k,block_extra h _ c j.val j.isLt k] at base
  exact base
 | copied t pos =>
  let p:=producer D b t.val.1
  let A:=signal D (classify D b) a p
  let C:=signal D (classify D b) c p
  change (∑_:Unit,(if ((A==true) && (C==false)) then 1 else 0 : Nat))=(if A && !C then 1 else 0)
  cases A <;> cases C <;> simp
theorem PNode.key_inj {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) :
  Function.Injective (PNode.key (D:=D) (b:=b)) := by
 intro n m eq
 cases n with
 | output =>
  cases m with
  | output=>rfl
  | produced j k=>have e:=congrArg Prod.fst eq;change 14+D.length=14+j.val at e;have:=j.isLt;omega
  | copied t pos=>have e:=congrArg Prod.snd eq;change 0=t.val.2 at e;omega
 | produced j k=>
  cases m with
  | output=>have e:=congrArg Prod.fst eq;change 14+j.val=14+D.length at e;have:=j.isLt;omega
  | produced i q=>
   have e:=congrArg Prod.fst eq
   change 14+j.val=14+i.val at e
   have same:j=i:=Fin.ext (by omega)
   subst i;rfl
  | copied t pos=>have e:=congrArg Prod.snd eq;change 0=t.val.2 at e;omega
 | copied t pos=>
  cases m with
  | output | produced =>have e:=congrArg Prod.snd eq;change t.val.2=0 at e;omega
  | copied q qpos=>have e:=ticketKey_inj h hb eq;subst q;rfl
theorem PNode.lift_inj {D:aJ}{b:F0→Nat}(n:PNode D b):Function.Injective n.lift:=by
 intro u v eq
 cases n with
 | copied=>exact @Subsingleton.elim Unit inferInstance u v
 | output | produced =>
  have se:=PSlot.original.inj eq
  exact eq_of_heq (Sigma.mk.inj_iff.mp se).2
abbrev Cell (D:aJ)(b:F0→Nat):=(n:PNode D b) × n.Occ
theorem packed_cap {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b):
  Function.Injective (fun c:Cell D b=>((c.1.lift c.2).token h hb,port ((c.1.lift c.2).reader h hb))):=by
 rintro ⟨n,i⟩ ⟨m,j⟩ eq
 have same:=PSlot.two_ports h hb eq
 have owners:=congrArg PSlot.owner same
 rw [PNode.ownership,PNode.ownership] at owners
 have nm:=PNode.key_inj h hb owners
 change n=m at nm
 subst m
 change n.lift i=n.lift j at same
 rw [PNode.lift_inj n same]
theorem zero_is_extra {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)
  (t:Ticket D b)(zero:t.val.2=0):Residual D b t.val.1:=by
 have ok:=(ticket_iff D b t.val.1 t.val.2).mp t.property
 exact ticket_nonraw h hb _ _ t.property (ok.2.2.resolve_left (not_not_intro zero))
noncomputable def ticketNode {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)
  (t:Ticket D b):PNode D b:=
 if zero:t.val.2=0 then
  let real:=zero_is_extra h hb t zero
  let j:Fin D.length:=⟨t.val.1-14,by have inner:=real.2.1;have:=real.1;unfold aO at inner;omega⟩
  .produced j (by
   apply (is_extra D b _).mpr
   have eq:14+j.val=t.val.1:=by dsimp[j];have:=real.1;omega
   rw [eq];exact real)
 else .copied t (by omega)
theorem ticket_node_key {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(t:Ticket D b):
  (ticketNode h hb t).key=ticketKey t:=by
 unfold ticketNode
 split
 ·rename_i zero
  have re:=zero_is_extra h hb t zero
  change (14+(t.val.1-14),0)=(stage (producer D b t.val.1),t.val.2)
  rw [residual_producer re,zero];congr 1;change 14+(t.val.1-14)=t.val.1;have:=re.1;omega
 ·rfl
theorem node_listed {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(n:PNode D b):
  n=.output ∨ ∃t:Ticket D b,ticketNode h hb t=n:=by
 cases n with
 | output=>exact Or.inl rfl
 | copied t pos=>right;exact ⟨t,by simp [ticketNode,show t.val.2≠0 by omega]⟩
 | produced j k=>
  right
  have re:=(is_extra D b _).mp k
  have mem:(⟨14+j.val,0⟩:P0)∈tickets D b:=
   (ticket_iff _ _ _ _).mpr ⟨re.2.1,by have:=re.2.2.1;omega,Or.inr re.2.2.2⟩
  let t:Ticket D b:=⟨_,mem⟩
  refine ⟨t,PNode.key_inj h hb ?_⟩
  rw [ticket_node_key]
  change (stage (producer D b (14+j.val)),0)=(14+j.val,0)
  rw [residual_producer re];rfl
theorem ticket_value {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(t:Ticket D b)(x:F0→Bool):
  (ticketNode h hb t).value x=signal D (classify D b) x (producer D b t.val.1):=by
 unfold ticketNode;split
 ·rename_i zero
  have re:=zero_is_extra h hb t zero
  rw [residual_producer re]
  change sim D _ x (14+(t.val.1-14))=sim D _ x t.val.1
  congr 1;have:=re.1;omega
 ·rfl
end
section
open Finset Surplus
theorem ordered_features {D:aJ} (h:a9 14 D) (size:D.length=27) {b:F0→Nat} (hb:dz 14 D b) :
  ∃pos:Ticket D b ≃ Fin (aN 14 D).card,
   ∀u v,before (ticketKey u) (ticketKey v) ↔ pos u<pos v := by
 classical
 let f:Ticket D b→Lex (Nat×Nat):=fun t=>toLex (ticketKey t)
 have inject:Function.Injective f:=fun _ _ eq=>ticketKey_inj h hb (congrArg ofLex eq)
 let keys:=univ.image f
 let g:Ticket D b→keys:=fun t=>⟨f t,mem_image.mpr ⟨t,mem_univ _,rfl⟩⟩
 have bij:Function.Bijective g:=by
  constructor
  ·exact fun _ _ e=>inject (congrArg Subtype.val e)
  ·intro y;obtain ⟨t,_,eq⟩:=mem_image.mp y.property;exact ⟨t,Subtype.ext eq⟩
 let eqv:=Equiv.ofBijective g bij
 have card:keys.card=(aN 14 D).card:=by
  simp [keys,Finset.card_image_of_injective _ inject,ticket_count h size hb]
 let sort:=keys.orderIsoOfFin card
 refine ⟨eqv.trans sort.symm.toEquiv,?_⟩
 intro u v
 change _ ↔ sort.symm (g u)<sort.symm (g v)
 rw [sort.symm.lt_iff_lt]
 exact Prod.Lex.toLex_lt_toLex.symm
theorem ticket_single {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b)
  (t:Ticket D b) (z:F0) : (ticketNode h hb t).value (single z)=val D (single z) t.val.1 := by
 rw [ticket_value]
 let w:=t.val.1
 have inner:=((ticket_iff D b w t.val.2).mp t.property).1
 by_cases n:Named D b w
 ·obtain ⟨v,hv,ev⟩:=n
  change signal D _ (single z) (producer D b w)=_
  rw [←ev,named_producer hb v hv]
  have valEq:val D (single z) w=true ↔ z=v:=by rw [←bD,←ev,(hb v hv).2.1,mem_singleton]
  change decide (v=z)=val D (single z) w
  by_cases eq:v=z
  ·simpa [eq] using (valEq.mpr eq.symm).symm
  ·rw [decide_eq_false eq];cases actual:val D (single z) w
   ·rfl
   ·exact (eq (valEq.mp actual).symm).elim
 ·have re:=ticket_nonraw h hb w t.val.2 t.property n
  change signal D _ (single z) (producer D b w)=_
  rw [residual_producer re]
  exact sim_single h.1 (usual hb) z w (by unfold aO at inner;omega)
theorem exact_empty {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b):
  (univ.filter (fun t:Ticket D b=>∀z:F0,(ticketNode h hb t).value (single z)=false)).card=bu 14 D:=by
 classical
 let E:Finset (Ticket D b):=univ.filter (fun t=>∀z:F0,(ticketNode h hb t).value (single z)=false)
 have mem (t:Ticket D b):t∈E ↔ ¬(O 14 D t.val.1).Nonempty:=by
  simp only [E,mem_filter,mem_univ,true_and,ticket_single h hb]
  constructor
  ·rintro off ⟨z,hz⟩
   have on:=bD.mp hz;rw [off] at on;contradiction
  ·intro off z;cases eq:val D (single z) t.val.1
   ·rfl
   ·exact (off ⟨z,bD.mpr eq⟩).elim
 have ident:E.image Subtype.val=(tickets D b).filter (fun t=>¬(O 14 D t.1).Nonempty):=by
  ext t
  constructor
  ·rintro g;obtain ⟨u,hu,rfl⟩:=mem_image.mp g;exact mem_filter.mpr ⟨u.property,(mem u).mp hu⟩
  ·intro ht;obtain ⟨ht,off⟩:=mem_filter.mp ht
   exact mem_image.mpr ⟨⟨t,ht⟩,(mem _).mpr off,rfl⟩
 have both:=congrArg Finset.card ident
 rw [Finset.card_image_of_injective _ Subtype.val_injective,empty_tickets h hb] at both
 exact both
theorem PSlot.ineligible_literal {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)
  {z:F0}(no:z∉aW 14 D)(s:PSlot D b):
  s.token h hb=(.inl z,0) ↔ ∃u:Slot D (classify D b),s=.original u∧u.tag=.inl z:=by
 classical
 cases s with
 | original u =>
  constructor
  ·intro eq;exact ⟨u,rfl,congrArg Prod.fst eq⟩
  ·rintro ⟨s,eq,tag⟩;cases PSlot.original.inj eq
   have small:=small_ineligible (b:=b) no
   have f:fuel D b u.tag-2=0:=by rw [tag];omega
   change (u.tag,min _ (fuel D b u.tag-2))=(Sum.inl z,0)
   exact Prod.ext tag (by simp only [f,Nat.min_zero])
 | identity t pos =>
  constructor
  ·intro eq
   have p:=congrArg Prod.fst eq
   change producer D b t.val.1=Sum.inl z at p
   unfold producer at p
   split at p
   ·rename_i n
    exact (no (Sum.inl.inj p ▸ (Classical.choose_spec n).1)).elim
   ·contradiction
  ·rintro ⟨_,e,_⟩;contradiction
end
section
open Finset Surplus
theorem Term.mask_eval (t:Term)(bit:Bool)(x:F0→Bool)(y:Nat→Bool)(i:t.Occ)
  (on:t.mask bit x y i=true):t.eval x y=bit:=by
 induction t with
 | zero=>exact nomatch i
 | raw _ | hole _=>exact beq_iff_eq.mp on
 | gate k l r il ir =>
  cases i with
  | inl i =>
   have left:=il i (Bool.and_eq_true_iff.mp on).1
   cases bit <;> cases k <;> simp_all [Term.mask,Term.eval,dm]
  | inr i =>
   obtain ⟨ri,other⟩:=Bool.and_eq_true_iff.mp on
   have right:=ir i ri
   have left:l.eval x y=k:=beq_iff_eq.mp other
   cases bit <;> cases k <;> simp_all [Term.eval,dm]
theorem PNode.mask_value {D:aJ}(h:a9 14 D){b:F0→Nat}(n:PNode D b)(i:n.Occ)
  (bit:Bool)(x:F0→Bool)(on:(n.lift i).mask bit x=true):n.value x=bit:=by
 cases n with
 | output=>exact Term.mask_eval _ bit x _ _ on
 | produced j k =>
  have e:=Term.mask_eval (block D (classify D b) j.val) bit x (sim D (classify D b) x) i on
  exact (block_extra h _ x j.val j.isLt k).symm.trans e
 | copied t pos=>exact beq_iff_eq.mp on
theorem dm_mono (k a b c d:Bool)(ac:a=true→c=true)(bd:b=true→d=true)(on:dm k a b=true):
  dm k c d=true:=by
 cases k with
 | false =>exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp on).imp ac bd)
 | true =>obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp on;exact Bool.and_eq_true_iff.mpr ⟨ac x,bd y⟩
theorem sim_mono {D:aJ} (wf:aV 14 D) (m:Nat→Mode) (a c:F0→Bool) (le:∀z,a z=true→c z=true) :
  ∀ w<14+D.length,sim D m a w=true→sim D m c w=true := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw on
  by_cases raw':w<14
  ·let i:F0:=⟨w,raw'⟩
   rw [show sim D m a w=a i from sim_raw D m a i] at on
   rw [show sim D m c w=c i from sim_raw D m c i];exact le i on
  ·let j:=w-14
   have eq:w=14+j:=by dsimp[j];omega
   have hj:j<D.length:=by dsimp[j];omega
   have bounds:=wf j hj
   have get (u:Nat) (uw:u<w) : reset (m u) a (sim D m a u)=true→ reset (m u) c (sim D m c u)=true := by
    cases k:m u with
    | pass | extra =>exact ih u uw (by omega)
    | label z =>exact le z
   rw [eq,sim_gate wf m a j hj] at on
   rw [eq,sim_gate wf m c j hj]
   exact dm_mono _ _ _ _ _ (get (aZ D j) (by omega)) (get (aY D j) (by omega)) on
theorem ticket_mono {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(t:Ticket D b)
  (a c:F0→Bool)(le:∀z,a z=true→c z=true):
  (ticketNode h hb t).value a=true→(ticketNode h hb t).value c=true:=by
 rw [ticket_value,ticket_value]
 by_cases n:Named D b t.val.1
 ·obtain ⟨z,hz,e⟩:=n;rw [←e,named_producer hb z hz];exact le z
 ·have re:=ticket_nonraw h hb _ _ t.property n
  rw [residual_producer re];exact sim_mono h.1 (classify D b) a c le t.val.1 (lt_trans re.2.1 (by unfold aO;omega))
theorem ineligible_single {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)
  (t:Ticket D b){v:F0}(un:v∉aW 14 D):(ticketNode h hb t).value (single v)=false:=by
 rw [ticket_single]
 cases e:val D (single v) t.val.1
 ·rfl
 ·have use:=((ticket_iff D b t.val.1 t.val.2).mp t.property).2.1
  exact (un (gq.mpr ⟨t.val.1,by omega,bD.mpr e⟩)).elim
theorem sim_mono_all (D:aJ) (m:Nat→Mode) (a c:F0→Bool) (le:∀z,a z=true→c z=true) :
  ∀w,sim D m a w=true→sim D m c w=true := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro on
  by_cases raw':w<14
  ·let i:F0:=⟨w,raw'⟩
   rw [show sim D m a w=a i from sim_raw D m a i] at on
   rw [show sim D m c w=c i from sim_raw D m c i];exact le i on
  ·rw [sim,dite_eq_right raw'] at on ⊢
   split at on <;> rename_i cond
   ·rw [dite_eq_left cond]
    have get (u:Nat) (uw:u<w) : reset (m u) a (sim D m a u)=true→ reset (m u) c (sim D m c u)=true := by
     cases k:m u with
     | pass | extra=>exact ih u uw
     | label z=>exact le z
    exact dm_mono _ _ _ _ _ (get _ cond.1) (get _ cond.2) on
   ·contradiction
theorem Term.eval_mono (t:Term)(a c:F0→Bool)(x y:Nat→Bool)
  (rawLe:∀z,a z=true→c z=true)(extraLe:∀w,x w=true→y w=true):
  t.eval a x=true→t.eval c y=true:=by
 induction t with
 | zero=>simp [Term.eval]
 | raw z=>exact rawLe z
 | hole w=>exact extraLe w
 | gate k l r il ir=>exact dm_mono _ _ _ _ _ il ir
theorem main_single {D:aJ} (h:a9 14 D) (hD:be D) {b:F0→Nat} (hb:dz 14 D b) (z:F0) :
  (PNode.output (D:=D) (b:=b)).value (single z)=false := by
 let m:=classify D b
 obtain ⟨p,l,pl,cz⟩:=all_critical_cover z
 have le (v:F0) (yes:single z v=true) : critical p l v=true := by
  have vz:v=z:=by simpa [single] using yes
  simpa [vz] using cz
 change table D m (single z) D.length=false
 cases on:table D m (single z) D.length
 ·rfl
 ·have hit:=(main D m).eval_mono _ _ _ _ le (sim_mono_all D m _ _ le) (by simpa [table,block] using on)
  rw [main_negative h hD (usual hb) p l pl] at hit;contradiction
end
section
open Finset Surplus
theorem ticket_not_raw {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(t:Ticket D b)(z:F0):
  (producer D b t.val.1,t.val.2)≠(Sum.inl z,0):=by
 intro e
 have zero:=congrArg Prod.snd e
 have re:=zero_is_extra h hb t zero
 have tag:=congrArg Prod.fst e
 change producer D b t.val.1=Sum.inl z at tag
 rw [residual_producer re] at tag;contradiction
abbrev Name (D:aJ)(b:F0→Nat):=F0⊕Ticket D b
noncomputable def Name.token {D:aJ}{b:F0→Nat}:Name D b→Producer×Nat
 | .inl z=>(.inl z,0)
 | .inr t=>(producer D b t.val.1,t.val.2)
theorem Name.injective {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) :
  Function.Injective (Name.token (D:=D) (b:=b)) := by
 intro u v eq
 cases u with
 | inl z =>
  cases v with
  | inl y => exact congrArg Sum.inl (Sum.inl.inj (congrArg Prod.fst eq))
  | inr t => exact (ticket_not_raw h hb t z eq.symm).elim
 | inr t =>
  cases v with
  | inl z => exact (ticket_not_raw h hb t z eq).elim
  | inr s =>
   have wireEq:=congrArg (fun p:Producer×Nat=>wire D b p.1) eq
   change wire D b (producer D b t.val.1)=wire D b (producer D b s.val.1) at wireEq
   rw [producer_wire,producer_wire] at wireEq
   exact congrArg Sum.inr (Subtype.ext (Sigma.ext wireEq (heq_of_eq (congrArg Prod.snd eq))))
theorem exists_name {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(s:PSlot D b):
  ∃l:Name D b,Name.token l=s.token h hb:=by
 rcases s.feature_input h hb with ⟨z,eq⟩|⟨t,eq,_⟩
 ·exact ⟨.inl z,eq.symm⟩
 ·exact ⟨.inr t,eq.symm⟩
noncomputable def PSlot.name {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(s:PSlot D b):
  Name D b:=Classical.choose (exists_name h hb s)
theorem PSlot.name_spec {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(s:PSlot D b):
  Name.token (s.name h hb)=s.token h hb:=Classical.choose_spec (exists_name h hb s)
theorem ticket_proper {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)(t:Ticket D b):
  ticketNode h hb t≠.output:=by unfold ticketNode;split <;> intro e <;> contradiction
noncomputable def indexTickets {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b ≃ Fin q)(i:Fin (q+1)):PNode D b:=
 if hi:i.val<q then ticketNode h hb (pos.symm ⟨i.val,hi⟩) else .output
theorem index_last {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q):indexTickets h hb pos (Fin.last q)=.output:=by simp [indexTickets]
theorem index_feature {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(t:Ticket D b):
  indexTickets h hb pos (pos t).castSucc=ticketNode h hb t:=by simp [indexTickets]
theorem index_bij {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q):Function.Bijective (indexTickets h hb pos):=by
 constructor
 ·intro i j eq
  unfold indexTickets at eq
  split at eq <;> split at eq
  ·rename_i l r
   have key:=congrArg PNode.key eq
   rw [ticket_node_key,ticket_node_key] at key
   have e:=(ticketKey_inj h hb key)
   have f:=congrArg Fin.val (pos.symm.injective e)
   exact Fin.ext f
  ·exact (ticket_proper h hb _ eq).elim
  ·exact (ticket_proper h hb _ eq.symm).elim
  ·apply Fin.ext;have:=i.isLt;have:=j.isLt;omega
 ·intro n;rcases node_listed h hb n with out|⟨t,eq⟩
  ·exact ⟨Fin.last q,(index_last h hb pos).trans out.symm⟩
  ·exact ⟨(pos t).castSucc,(index_feature h hb pos t).trans eq⟩
noncomputable def hosts {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b ≃ Fin q):Fin (q+1)≃PNode D b:=Equiv.ofBijective _ (index_bij h hb pos)
noncomputable def labels {D:aJ}{b:F0→Nat}{q:Nat}(pos:Ticket D b ≃ Fin q):
  Name D b≃Fin (14+q):=(Equiv.sumCongr (Equiv.refl _) pos).trans finSumFinEquiv
theorem labels_raw {D:aJ}{b:F0→Nat}{q:Nat}(pos:Ticket D b≃Fin q)(z:F0):
  labels pos (.inl z)=Fin.castAdd q z:=rfl
theorem labels_feature {D:aJ}{b:F0→Nat}{q:Nat}(pos:Ticket D b≃Fin q)(t:Ticket D b):
  labels pos (.inr t)=Fin.natAdd 14 (pos t):=rfl
noncomputable def portID {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(c:Cell D b):Fin (14+q)×Fin 2:=
 (labels pos ((c.1.lift c.2).name h hb),port ((c.1.lift c.2).reader h hb))
theorem portID_inj {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q):Function.Injective (portID h hb pos):=by
 intro a c eq
 have name:=(labels pos).injective (congrArg Prod.fst eq)
 have tok:=congrArg Name.token name
 rw [PSlot.name_spec,PSlot.name_spec] at tok
 have side:=congrArg (fun p:Fin (14+q)×Fin 2=>p.2) eq
 exact packed_cap h hb (Prod.ext tok side)
theorem PSlot.ineligible_port {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b)
  (s:PSlot D b){z:F0}(un:z∉aW 14 D)(eq:s.name h hb=.inl z):port (s.reader h hb)=0:=by
 have t:=s.name_spec h hb
 rw [eq] at t
 obtain ⟨u,rfl,tag⟩:=(PSlot.ineligible_literal h hb un s).mp t.symm
 have rank:=rank_small h hb u.tag u rfl
 have low:fuel D b u.tag≤1:=tag ▸ small_ineligible (b:=b) un
 change (if rankIn D b u.tag u rfl≤fuel D b u.tag-2 then (0:Fin 2) else 1)=0
 rw [ite_eq_left (by omega)]
end
section
open Finset Surplus
abbrev Port (q:Nat):=Fin (14+q)×Fin 2
abbrev Input:=F0→Bool
def ends (i:Fin 21):F0×F0:=
 let p:=GateLowerBound._B.e8.getD i.val (0,7);(Fin.ofNat 14 p.1,Fin.ofNat 14 p.2)
set_option maxHeartbeats 0 in
theorem end_edge: ∀i:Fin 21,aH (ends i).1 (ends i).2:=by decide +kernel
def criticalTest (i:Fin 21):Fin 56:=⟨i.val,by have:=i.isLt;omega⟩
def singletonTest (v:F0):Fin 56:=⟨21+v.val,by have:=v.isLt;omega⟩
def flagTest (i:Fin 21):Fin 56:=⟨35+i.val,by have:=i.isLt;omega⟩
def flagRow (i:Fin 21):Fin 35:=⟨i.val,by have:=i.isLt;omega⟩
def rowTest (r:Fin 35):Fin 56:=if e:r.val<21 then flagTest ⟨r.val,e⟩ else ⟨r.val,by have:=r.isLt;omega⟩
def testMask (i:Fin 56):Nat:=(0x2100240050102010802208040810104100820200888011004041200208080821004101020600040008001000200040008001000200040008001000200043182488a0518312115108c06912282122910d0600d11284a30410a520e088241b0131050a >>> (14*i.val)) &&& 16383
def testInput (i:Fin 56)(z:F0):Bool:=(testMask i).testBit z.val
theorem test_critical (i:Fin 21):testInput (criticalTest i)=critical (ends i).1 (ends i).2:=by
 funext z
 revert i z
 decide +kernel
theorem test_single (v:F0):testInput (singletonTest v)=single v:=by
 funext z
 revert v z
 decide +kernel
theorem test_flag (i:Fin 21):testInput (flagTest i)=aL (ends i).1 (ends i).2:=by
 funext z
 revert i z
 decide +kernel
theorem row_flag (i:Fin 21):rowTest (flagRow i)=flagTest i:=by simp [rowTest,flagRow,i.isLt]
noncomputable def lookup {A B:Type}(f:A→B)(v:B):Option A:=
 open Classical in if h:∃a,f a=v then some (Classical.choose h) else none
theorem lookup_of {A B:Type}{f:A→B}(inj:Function.Injective f)(a:A):lookup f (f a)=some a:=by
 classical
 have e:∃t,f t=f a:=⟨a,rfl⟩
 simp only [lookup,dite_eq_left e,Option.some.injEq]
 exact inj (Classical.choose_spec e)
theorem lookup_spec {A B:Type}{f:A→B}{v:B}{a:A}(h:lookup f v=some a):f a=v:=by
 classical
 unfold lookup at h;split at h
 ·rename_i e
  exact Option.some.inj h ▸ Classical.choose_spec e
 ·contradiction
structure Tables (q:Nat) where
 value:Fin (q+1)→Fin 56→Bool
 host:Port q→Fin (q+1)
 live:Port q→Bool
 row:Port q→Fin 35→Bool
 col:Port q→Fin 56→Bool
noncomputable def compile {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
   (pos:Ticket D b≃Fin q):Tables q:=
 let id:=portID h hb pos
 let node:=hosts h hb pos
 { value:=fun f c=>(node f).value (testInput c)
   host:=fun p=>((lookup id p).map (fun c=>node.symm c.1)).getD (Fin.last q)
   live:=fun p=>(lookup id p).isSome
   row:=fun p r=>(lookup id p).any (fun c=>(c.1.lift c.2).mask true (testInput (rowTest r)))
   col:=fun p i=>(lookup id p).any (fun c=>(c.1.lift c.2).mask false (testInput i)) }
theorem compiled_cell {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(c:Cell D b):
  let T:=compile h hb pos
  let p:=portID h hb pos c
  T.live p=true∧T.host p=(hosts h hb pos).symm c.1 ∧
  (∀r,T.row p r=(c.1.lift c.2).mask true (testInput (rowTest r))) ∧
  (∀i,T.col p i=(c.1.lift c.2).mask false (testInput i)):=by
 simp [compile,lookup_of (portID_inj h hb pos)]
theorem port_cases {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(p:Port q):
  let T:=compile h hb pos
  (T.live p=false∧(∀r,T.row p r=false) ∧ ∀i,T.col p i=false) ∨ ∃c:Cell D b,portID h hb pos c=p:=by
 cases k:lookup (portID h hb pos) p with
 | none=>left;simp [compile,k]
 | some c=>exact Or.inr ⟨c,lookup_spec k⟩
theorem local_unique {D:aJ}(h:a9 14 D){b:F0→Nat}(n:PNode D b)(a d:Input)
  (yes:n.value a=true)(no:n.value d=false):
  ∃!i:n.Occ,(n.lift i).mask true a=true∧(n.lift i).mask false d=true:=by
 classical
 let S:Finset n.Occ:=univ.filter (fun i=>(n.lift i).mask true a=true∧(n.lift i).mask false d=true)
 have cov:=PNode.cover h n a d
 have one:S.card=1:=by
  rw [yes,no] at cov
  change (∑ i:n.Occ,if (n.lift i).mask true a && (n.lift i).mask false d then 1 else 0)=1 at cov
  simpa only [S,card_filter,←Bool.and_eq_true] using cov
 obtain ⟨i,si⟩:=card_eq_one.mp one
 have mem:i∈S:=by rw [si];simp
 refine ⟨i,(mem_filter.mp mem).2,?_⟩
 intro j hj
 have e:j∈S:=mem_filter.mpr ⟨mem_univ _,hj⟩
 simpa [si] using e
theorem global_unique {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) {q:Nat}
  (pos:Ticket D b≃Fin q) (f:Fin (q+1)) (r:Fin 35) (i:Fin 56)
  (yes:(compile h hb pos).value f (rowTest r)=true) (no:(compile h hb pos).value f i=false) :
  ∃!p:Port q,(compile h hb pos).host p=f ∧ (compile h hb pos).row p r=true ∧ (compile h hb pos).col p i=true := by
 let n:=hosts h hb pos f
 let id:=portID h hb pos
 let T:=compile h hb pos
 obtain ⟨j,ji,uniq⟩:=local_unique h n (testInput (rowTest r)) (testInput i) yes no
 let c:Cell D b:=⟨n,j⟩
 have rc:=compiled_cell h hb pos c
 refine ⟨id c,⟨rc.2.1.trans ((hosts h hb pos).symm_apply_apply f),(rc.2.2.1 r).trans ji.1,
  (rc.2.2.2 i).trans ji.2⟩,?_⟩
 rintro p ⟨pf,pr,pi⟩
 rcases port_cases h hb pos p with ⟨_,empty,_⟩|⟨⟨m,k⟩,eq⟩
 ·rw [empty r] at pr;contradiction
 ·subst p
  have rr:=compiled_cell h hb pos ⟨m,k⟩
  have mn:m=n:=by
   have host:=rr.2.1.symm.trans pf
   have back:=congrArg (hosts h hb pos) host
   simpa only [Equiv.apply_symm_apply] using back
  subst m
  have idx:k=j:=uniq k ⟨(rr.2.2.1 r).symm.trans pr,(rr.2.2.2 i).symm.trans pi⟩
  subst k;rfl
end
section
open Finset Surplus
def Tables.literal {q:Nat} (T:Tables q) (v:Fin (14+q)) (i:Fin 56) : Bool :=
 Fin.addCases (fun z:F0=>testInput i z) (fun j:Fin q=>T.value j.castSucc i) v
structure Valid {q:Nat} (I:Finset F0) (E:Nat) (T:Tables q) : Prop where
 output : ∀c,T.value (Fin.last q) c=decide (35≤c.val)
 monotone : ∀f:Fin q,∀a d:Fin 56,(∀z,testInput a z=true→testInput d z=true)→
  T.value f.castSucc a=true→T.value f.castSucc d=true
 emptyCount : (univ.filter (fun f:Fin q=>∀v:F0,T.value f.castSucc (singletonTest v)=false)).card=E
 noIneligibleSingleton : ∀v∈I,∀f:Fin q,T.value f.castSucc (singletonTest v)=false
 coverage : ∀g r c,T.value g (rowTest r)=true→T.value g c=false→
  ∃!p:Port q,T.host p=g ∧ T.row p r=true ∧ T.col p c=true
 rowSound : ∀p r,T.row p r=true→T.live p=true ∧ T.value (T.host p) (rowTest r)=true ∧
  T.literal p.1 (rowTest r)=true
 colSound : ∀p c,T.col p c=true→T.live p=true ∧ T.value (T.host p) c=false ∧ T.literal p.1 c=false
 earlier : ∀f:Fin q,∀k:Fin 2,T.live (Fin.natAdd 14 f,k)=true→f.val<(T.host (Fin.natAdd 14 f,k)).val
 onePort : ∀v∈I,T.live (Fin.castAdd q v,1)=false
 located : ∀v∈I,
  let p:Port q:=(Fin.castAdd q v,0)
  T.live p=true ∧
  (∀e,((ends e).1=v ∨ (ends e).2=v)→T.row p (flagRow e)=true) ∧
  (∀e,(∃z,aH v z ∧ testInput (criticalTest e) z=true)→T.col p (criticalTest e)=true) ∧
  (∀a d:Fin 56,(∀z,z≠v→testInput a z=true→testInput d z=true)→
   ∀j:Fin q,j.val<(T.host p).val→T.value j.castSucc a=true→T.value j.castSucc d=true) ∧
  (∀z:F0,T.value (T.host p) (singletonTest z)=false)
theorem host_feature {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(t:Ticket D b):
  hosts h hb pos (pos t).castSucc=ticketNode h hb t:=index_feature h hb pos t
theorem compiled_feature {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(t:Ticket D b)(i:Fin 56):
  (compile h hb pos).value (pos t).castSucc i=(ticketNode h hb t).value (testInput i):=by
 change (hosts h hb pos _).value _=_
 rw [host_feature]
theorem label_value {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) {q:Nat}
  (pos:Ticket D b≃Fin q) (s:PSlot D b) (i:Fin 56) :
  (compile h hb pos).literal (labels pos (s.name h hb)) i =
   signal D (classify D b) (testInput i) (s.token h hb).1 := by
 have eq:=s.name_spec h hb
 rw [←eq]
 cases n:s.name h hb with
 | inl z =>
  rw [labels_raw,Tables.literal,Fin.addCases_left];rfl
 | inr t =>
  rw [labels_feature,Tables.literal,Fin.addCases_right,compiled_feature,ticket_value];rfl
theorem mask_implications {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) {q:Nat}
  (pos:Ticket D b≃Fin q) :
  let T:=compile h hb pos
  (∀p r,T.row p r=true→T.live p=true ∧ T.value (T.host p) (rowTest r)=true ∧ T.literal p.1 (rowTest r)=true) ∧
  (∀p i,T.col p i=true→T.live p=true ∧ T.value (T.host p) i=false ∧ T.literal p.1 i=false) := by
 constructor
 ·intro p r on
  rcases port_cases h hb pos p with ⟨_,dead,_⟩|⟨c,rfl⟩
  ·rw [dead r] at on;contradiction
  have fact:=compiled_cell h hb pos c
  have marked:=(fact.2.2.1 r).symm.trans on
  refine ⟨fact.1,?_,?_⟩
  ·rw [fact.2.1];change ((hosts h hb pos) ((hosts h hb pos).symm c.1)).value _=true
   rw [Equiv.apply_symm_apply];exact PNode.mask_value h c.1 c.2 true _ marked
  ·rw [show (portID h hb pos c).1=labels pos ((c.1.lift c.2).name h hb) from rfl,label_value]
   exact PSlot.supports h hb _ true _ marked
 ·intro p i on
  rcases port_cases h hb pos p with ⟨_,_,dead⟩|⟨c,rfl⟩
  ·rw [dead i] at on;contradiction
  have fact:=compiled_cell h hb pos c
  have marked:=(fact.2.2.2 i).symm.trans on
  refine ⟨fact.1,?_,?_⟩
  ·rw [fact.2.1];change ((hosts h hb pos) ((hosts h hb pos).symm c.1)).value _=false
   rw [Equiv.apply_symm_apply];exact PNode.mask_value h c.1 c.2 false _ marked
  ·rw [show (portID h hb pos c).1=labels pos ((c.1.lift c.2).name h hb) from rfl,label_value]
   exact PSlot.supports h hb _ false _ marked
set_option maxHeartbeats 0 in
theorem earlier_port {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) {q:Nat}
  (pos:Ticket D b≃Fin q) (sorted:∀u v,before (ticketKey u) (ticketKey v) ↔ pos u<pos v)
  (f:Fin q) (k:Fin 2) (alive:(compile h hb pos).live (Fin.natAdd 14 f,k)=true) :
  f.val<((compile h hb pos).host (Fin.natAdd 14 f,k)).val := by
 rcases port_cases h hb pos (Fin.natAdd 14 f,k) with ⟨dead,_,_⟩|⟨c,eq⟩
 ·rw [dead] at alive;contradiction
 rw [←eq,(compiled_cell h hb pos c).2.1]
 let t:=pos.symm f
 let s:=c.1.lift c.2
 have e:s.name h hb=.inr t:=(labels pos).injective (by
  rw [labels_feature,pos.apply_symm_apply];exact congrArg Prod.fst eq)
 have tok:=s.name_spec h hb
 rw [e] at tok
 have ord:before (ticketKey t) c.1.key := by
  rcases s.feature_input h hb with ⟨z,zr⟩|⟨u,uf,prior⟩
  ·exact (ticket_not_raw h hb t z (tok.trans zr)).elim
  ·have match':(Name.token (Sum.inr t:Name D b))=Name.token (.inr u):=tok.trans uf
   have ue:=Sum.inr.inj (Name.injective h hb match')
   rw [←ue] at prior;exact (PNode.ownership c.1 c.2) ▸ prior
 rcases node_listed h hb c.1 with root|⟨u,ue⟩
 ·have index:(hosts h hb pos).symm c.1=Fin.last q:=by
   apply (hosts h hb pos).injective
   rw [Equiv.apply_symm_apply];exact root.trans (index_last h hb pos).symm
  rw [index];exact f.isLt
 ·have index:(hosts h hb pos).symm c.1=(pos u).castSucc:=by
   apply (hosts h hb pos).injective
   rw [Equiv.apply_symm_apply];exact ue.symm.trans (host_feature h hb pos u).symm
  rw [index]
  have before':before (ticketKey t) (ticketKey u):=(ticket_node_key h hb u) ▸ (ue ▸ ord)
  simpa [t] using (sorted t u).mp before'
theorem one_port {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(v:F0)(iv:v∉aW 14 D):
  (compile h hb pos).live (Fin.castAdd q v,1)=false:=by
 rcases port_cases h hb pos (Fin.castAdd q v,1) with ⟨dead,_,_⟩|⟨c,eq⟩
 ·exact dead
 ·have named:((c.1.lift c.2).name h hb)=.inl v:=(labels pos).injective (congrArg Prod.fst eq)
  have zero:=PSlot.ineligible_port h hb _ iv named
  have one:=congrArg Prod.snd eq
  change port ((c.1.lift c.2).reader h hb)=1 at one
  rw [zero] at one;contradiction
end
section
open Finset Surplus
theorem original_cell {D:aJ}{b:F0→Nat}(s:Slot D (classify D b)):
  ∃c:Cell D b,c.1.lift c.2=.original s:=by
 obtain ⟨⟨j,sz⟩,i⟩:=s
 by_cases inside:j<D.length
 ·have ext:classify D b (14+j)=.extra:=by
   by_contra notExtra
   have emp:block D (classify D b) j=.zero:=by
    rw [block,ite_eq_left inside]
    cases k:classify D b (14+j) <;> simp_all [definition]
   change (block D (classify D b) j).Occ at i
   rw [emp] at i;exact nomatch i
  exact ⟨⟨.produced ⟨j,inside⟩ ext,i⟩,rfl⟩
 ·have eq:j=D.length:=by omega
  subst j;exact ⟨⟨.output,i⟩,rfl⟩
theorem output_table {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(i:Fin 56):
  (compile h hb pos).value (Fin.last q) i=decide (35 ≤ i.val):=by
 change (indexTickets h hb pos (Fin.last q)).value (testInput i)=_
 rw [index_last]
 by_cases low:i.val<21
 ·let e:Fin 21:=⟨i.val,low⟩
  have eq:i=criticalTest e:=Fin.ext rfl
  rw [eq,test_critical]
  simpa [PNode.value,table,block,criticalTest,show ¬(35 ≤ e.val) by have:=e.isLt;omega]
   using main_negative h hD (usual hb) _ _ (end_edge e)
 by_cases mid:i.val<35
 ·let v:F0:=⟨i.val-21,by omega⟩
  have eq:i=singletonTest v:=Fin.ext (by dsimp [v,singletonTest];omega)
  rw [eq,test_single];simpa [singletonTest,show ¬(35 ≤ 21+v.val) by have:=v.isLt;omega] using main_single h hD hb v
 ·let e:Fin 21:=⟨i.val-35,by have:=i.isLt;omega⟩
  have eq:i=flagTest e:=Fin.ext (by dsimp [flagTest,e];omega)
  rw [eq,test_flag]
  simpa [PNode.value,table,block,flagTest] using main_positive h hD (usual hb) _ _ (end_edge e)
end
end Holes
end Fano
end
namespace GateLowerBound
open Finset
open PEqualNP.CircuitLowerBounds
def finiteFamily:List o:=
 [∅,{0},{0,1},{0,9},{0,1,2},{0,1,3},{0,1,11},
  {0,1,2,3},{0,1,2,5},{0,1,2,11},{0,1,11,12},{0,1,2,3,4},{0,1,2,5,11}]
theorem canonicalFamily {I:o}(h:I∈_B.d3)(size:I.card≤5):I∈finiteFamily:=by
 rcases _B.mN I h with seven|six|⟨_,rfl|rfl⟩|⟨_,rfl|rfl|rfl|rfl⟩|⟨_,rfl|rfl|rfl⟩|⟨_,rfl|rfl⟩|⟨_,rfl⟩
 ·omega
 ·omega
 all_goals decide
end GateLowerBound
open PEqualNP.Outside.L_meta_11158.GateLowerBound renaming aE → bo,aW → bi,gb → eX,ao → ba,fY → fO,kN → jS,lU → pJ,j6 → me,co → d9,fG → eG,cP → d4,cB → dC,cr → de,ef → eU,fy → gQ,nQ → oH,aN → cl,iF → fJ,b7 → dp,df → fT,kG → o0,jK → nb,ke → ie
open PEqualNP.Outside.L_meta_11158.GateLowerBound._B renaming oC → pm,dT → gv,nc → ob,aK → bn,fo → nc
section
namespace Fano
section
open PEqualNP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Finset Relation
variable {n:Nat}{G:Fin n→Fin n→Prop}{D:aJ}
abbrev sS:=@Finset.singleton_subset_iff
abbrev eO:=@Finset.eq_empty_of_forall_notMem
abbrev nS:=@Ne.symm
lemma dZ (hG:bI G)(hS:aV n D)(hC:bG n G D)(v:Fin n)(b:Nat)(m:fK n D b v.val):O n D b⊆{v}:=by
 intro u hu;rw[mS];by_contra a3;obtain ⟨a1,k,l,-⟩:=hG;obtain ⟨z,a4,r⟩:=l v u (nS a3);have a2:val D (aL u z) b=true:=cf hS hu (by simp[aL]);have a5:val D (bs v (aL u z)) b=true:=cf hS hu (by simp[bs,aL]);have a0:=k5 hS _ _ v (eM v (aL u z)) b m (by rw[a2,a5]);have h1:¬cN G (aL u z):=by
  rintro ⟨a,c,h,ha,p⟩;simp only[aL,bO,dT] at ha p;rcases ha with ha|ha<;>rcases p with p|p<;>rw[ha,p] at h
  ·exact k _ h
  ·exact r h
  ·exact r (a1 _ _ h)
  ·exact k _ h
 have h2:cN G (bs v (aL u z)):=⟨v,z,a4,d7 v _,by simp[bs,aL]⟩;have h3:=(hC _).mpr h2;rw[← a0] at h3;exact h1 ((hC _).mp h3)
lemma dB (hG:bI G)(p:aV n D)(hC:bG n G D):∃b:Fin n->Nat,dz n D b:=by
 classical
 have h:∀v:Fin n,∃b,v∈aW n D->2≤aS D b/\O n D b={v}/\aU n D v.val b/\∀w,2≤aS D w->v∈O n D w->b≤w:=by
  intro v;by_cases m:v∈aW n D
  ·have k:∃w,2≤aS D w/\v∈O n D w:=gq.mp m;obtain ⟨h1,r⟩:=Nat.find_spec k
   have l:aU n D v.val (Nat.find k):=gQ p v _ r (λu hu huv=>by
    have:=Nat.find_min k hu;by_contra hc
    exact this ⟨Y,huv⟩)
   exact ⟨Nat.find k,λ_=>⟨h1,Subset.antisymm (dZ hG p hC v _ (c9 p l)) (sS.mpr r),l,λw hw1 hw2=>Nat.find_min' k ⟨hw1,hw2⟩⟩⟩
  ·exact ⟨0,λh=>absurd h m⟩
 choose b hb using h
 exact ⟨b,λv m=>hb v m⟩
lemma n0 (hG:bI G)(m:aV n D)(r:bG n G D){i:Fin n}(p:i∈aN n D){b:Nat}(k:aU n D i.val b)(hf:2≤aS D b):O n D b=∅:=by have h:=dZ hG m r i b (c9 m k);refine eO (λx hx=>?_);have l:=h hx;rw[mS] at l;have h2:=eG.mp p b (l▸hx);omega
lemma cr (hG:bI G)(h:a9 n D)(r:bG n G D){i:Fin n}(p:i∈aN n D):aU n D i.val (aO n D)\/∃b,aU n D i.val b/\2≤aS D b/\O n D b=∅:=by
 have l:i.val<n+D.length:=by have:=i.isLt;omega
 have hp:rG (bk n D) i.val (aO n D):=md h i.val l;rcases nb hp with k|⟨b,k,m⟩
 ·exact oL k
 ·exact oR ⟨b,k,m,n0 hG h.1 r p k m⟩
end
namespace Holes
section
open Finset Surplus
theorem chain_raw_occurs {D:aJ}(sh:aV 14 D)(b:F0→Nat){v:F0}{w:Nat}
  (path:aU 14 D v.val w):(pre D (classify D b) w).count (.inl v)>0:=by
 induction path with
 | refl=>rw[pre_raw];simp[Term.count]
 | @tail a c rest e ih=>
  obtain ⟨edge,fan⟩:=e
  obtain ⟨upper,lo,side⟩:=edge
  have eq:c=14+(c-14):=by omega
  have hj:c-14<D.length:=by omega
  have pass:classify D b a=.pass:=by simp[classify,fan]
  rw[eq,pre_gate sh _ _ hj,Term.count]
  rcases side with hs|hs
  ·rw[hs,pass,feed];omega
  ·rw[hs,pass,feed];omega
set_option maxHeartbeats 800000 in
theorem ineligible_main_chain {D:aJ} (h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b)
  {v:F0}(non:v∉aW 14 D)(owner:0<(main D (classify D b)).count (.inl v)):
  aU 14 D v.val (aO 14 D):=by
 rcases cr bn h (bl hD) (cl.mpr non) with chain|⟨w,chain,fan,empty⟩
 ·exact chain
 have lo:14≤w:=by
  by_contra! raw
  let z:F0:=⟨w,raw⟩
  have op:O 14 D w={z}:=du D z
  rw[op] at empty;exact Finset.singleton_ne_empty _ empty
 have inner:w<aO 14 D:=by have:=ew h.1 (show 1≤aS D w by omega);unfold aO;omega
 have mode:classify D b w=.extra:=by
  apply (is_extra ..).2
  refine ⟨lo,inner,fan,?_⟩
  rintro ⟨z,hz,rfl⟩
  rw[(hb z hz).2.1] at empty;exact Finset.singleton_ne_empty _ empty
 have cw:=chain_raw_occurs h.1 b chain
 let j:=w-14
 have hj:j<D.length:=by unfold j aO at *;omega
 have eq:14+j=w:=by dsimp[j];omega
 have cb:0<(block D (classify D b) j).count (.inl v):=by
  simpa only [block,hj,ite_true,eq,mode,definition] using cw
 let cnt:=fun t=>(block D (classify D b) t).count (.inl v)
 have add:cnt j+cnt D.length≤ ∑t∈range (D.length+1),cnt t:=by
  have sub:({j,D.length}:Finset Nat)⊆range (D.length+1):=by
   intro k ins;rcases mem_insert.mp ins with rfl|mem
   ·exact mem_range.mpr (by omega)
   ·rw[mem_singleton] at mem;exact mem_range.mpr (by omega)
  simpa only[sum_pair (ne_of_lt hj)] using
   (sum_le_sum_of_subset_of_nonneg (f:=cnt) sub (fun _ _ _=>Nat.zero_le _))
 change 0<cnt j at cb
 change cnt j+cnt D.length≤_ at add
 have root:0<cnt D.length:=by simpa[cnt,block] using owner
 have total:=blocks_count D (classify D b) (.inl v)
 change (∑t∈range (D.length+1),cnt t)=_ at total
 have sparse:=ineligible_cap h hb non
 omega
theorem slot_main_chain {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b)
  {v:F0}(non:v∉aW 14 D){s:Slot D (classify D b)}(last:s.1.val=D.length)(tag:s.tag=.inl v):
  aU 14 D v.val (aO 14 D):=by
 apply ineligible_main_chain h hD hb non
 have cnt:0<(block D (classify D b) s.1.val).count s.tag:=Term.tag_pos _ s.2
 simpa[tag,last,block] using cnt
theorem chain_no_branch_reach {D:aJ}(h:a9 14 D){v:F0}(chain:aU 14 D v.val (aO 14 D))
  {w:Nat}(fan:2≤aS D w):¬rG (bk 14 D) v.val w:=by
 intro reach
 have lt:w<aO 14 D:=by have:=ew h.1 (show 1≤aS D w by omega);unfold aO;omega
 rcases gj h.1 chain reach with after|⟨before,ne⟩
 ·have:=bV h.1 (fun _ _ e=>e) after;omega
 ·rcases cH before with eq|⟨c,ec,_⟩
  ·exact ne eq
  ·have:=ec.2;omega
theorem chain_flag_at_branch {D:aJ}(h:a9 14 D){v:F0}(chain:aU 14 D v.val (aO 14 D))
  (n:F0){w:Nat}(fan:2≤aS D w):val D (aL v n) w=val D (single n) w:=by
 by_contra ne
 apply chain_no_branch_reach h chain fan
 exact dt (fun _ _ e=>e.1) (gt h.1 (aL v n) (single n) v (fun k kv=>by simp[aL,single,kv]) w ne)
theorem protected_row_pure_root {D:aJ} (h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b)
  {v n:F0}(non:v∉aW 14 D)(chain:aU 14 D v.val (aO 14 D))(vn:aH v n):
  (pre D (classify D b) (aO 14 D)).eval (aL v n) (sim D (classify D b) (aL v n))=true:=by
 let x:=aL v n
 have legal:=usual hb
 have all:=sim_eq h.1 (classify D b) x (by
  intro w hw z hz
  left
  obtain ⟨el,bw,_⟩:=classified_label hz
  have fan:2≤aS D w:=bw ▸ (hb z el).1
  have sz:=chain_flag_at_branch h chain n fan
  have oz:O 14 D w={z}:=bw ▸ (hb z el).2.1
  have nz:val D (single n) w=decide (n=z):=by
   have sp:=bD (D:=D) (v:=n) (w:=w)
   rw[oz,mem_singleton] at sp
   by_cases iz:n=z
   ·rw[sp.mp iz];simp [iz]
   ·have nn:val D (single n) w=false:=Bool.eq_false_iff.mpr (fun hh=>iz (sp.mpr hh))
    simp [iz,nn]
  have exclude:z≠v:=fun eq=>non (eq ▸ el)
  rw[sz,nz]
  simp[x,aL,exclude,eq_comm])
 rw[definition_exact h.1 _ _ _ (by unfold aO;omega),all _ (by unfold aO;omega)]
 exact (hD _).mpr (jH vn)
theorem rootRejectsIndependent {D:aJ} (h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b)
  (x:F0→Bool)(independent:¬eA x):
  (pre D (classify D b) (aO 14 D)).eval x (sim D (classify D b) x)=false:=by
 rw[definition_exact h.1 _ _ _ (by unfold aO;omega)]
 exact Bool.eq_false_iff.mpr (fun on=>independent ((hD _).mp (sim_le h.1 (usual hb) x _ (by unfold aO;omega) on)))
end
section
open Finset Surplus
def saved (D:aJ)(m:Nat→Mode):Term:=
 merge .zero (List.ofFn (fun j:Fin D.length=>residual (m (14+j.val)) (pre D m (14+j.val))))
def priorityMain (D:aJ)(m:Nat→Mode):Term:=.gate false (pre D m (aO 14 D)) (saved D m)
theorem priorityMain_eval (D:aJ)(m:Nat→Mode)(x:F0→Bool)(y:Nat→Bool):
  (priorityMain D m).eval x y=(main D m).eval x y:=by
 apply Bool.eq_iff_iff.mpr
 simp only[priorityMain,Term.eval,gop_false,Bool.or_eq_true,main,saved,merge_on]
 simp[Term.eval]
theorem priorityMain_count (D:aJ)(m:Nat→Mode)(tag:F0⊕Nat):
  (priorityMain D m).count tag=(main D m).count tag:=by
 simp[priorityMain,main,saved,Term.count,merge_count]
def extendedColumn (P R:Term)(x:F0→Bool)(y:Nat→Bool)(extended:Bool) :
  (Term.gate false P R).Occ→Bool:=
 fun i=>if extended then Sum.elim (P.mask false x y) (fun _=>false) i
  else (Term.gate false P R).mask false x y i
theorem extendedColumn_supports (P R:Term)(x:F0→Bool)(y:Nat→Bool)(extended:Bool)
  (s:(Term.gate false P R).Occ)(on:extendedColumn P R x y extended s=true):
  Sum.elim x y ((Term.gate false P R).tag s)=false:=by
 cases extended with
 | false =>exact Term.supports _ false x y _ on
 | true =>cases s with
  | inl a=>exact Term.supports P false x y a on
  | inr b=>exact Bool.noConfusion (show false=true from on)
end
end Holes
namespace Selective
section
open Finset
abbrev X:=F0→Bool
def shore (v:F0):Bool:=decide (v.val<7)
def maximal (i:F0):X:=fun w=>decide (w=i) || (shore w != shore i && !aQ i w)
def tested (c:X):Prop:=(∃p l,aH p l∧c=critical p l) ∨ ∃i,c=maximal i
structure Net where
 S:Type
 last:Nat
 atWire:S → Nat
 tag:S → F0⊕Nat
 row:S → X → Prop
 col:S → X → Prop
 signal:Nat → X → Bool
 required:Nat → X → X → Prop
 cover:∀w r c,required w r c → ∃s,atWire s=w ∧ row s r ∧ col s c
 unique:∀s t r c,atWire s=atWire t → row s r → col s c → row t r → col t c → s=t
 rawAt:∀s r c z,tag s=.inl z → row s r → col s c → r z=true ∧ c z=false
 extraAt:∀s r c k,tag s=.inr k → row s r → col s c → k<atWire s ∧ signal k r=true ∧ signal k c=false
 internal:∀h<last,∀r c,signal h r=true → signal h c=false → required h r c
 rowOn:∀s r,atWire s<last → row s r → signal (atWire s) r=true
 colOff:∀s c,atWire s<last → col s c → signal (atWire s) c=false
 mono:∀h<last,∀z c,c z=true → signal h (single z)=true → signal h c=true
 output:∀k n p l,aH k n → aH p l → required last (aL k n) (critical p l)
 two:∀s t u n,tag s=.inl n → tag t=.inl n → tag u=.inl n → s≠t → u=s ∨ u=t
theorem Net.source (P:Net){r c:X}{n:F0}{h:Nat}(bound:h≤P.last)(active:P.required h r c)
  (only:∀z,r z=true → c z=false → z=n):
  ∃s,P.atWire s≤h ∧ P.tag s=.inl n ∧ P.row s r ∧ P.col s c:=by
 induction h using Nat.strong_induction_on with
 | _ h ih =>
  obtain ⟨s,loc,yes,no⟩:=P.cover h r c active
  cases tag:P.tag s with
  | inl z=>
   obtain ⟨yr,nc⟩:=P.rawAt s r c z tag yes no
   exact ⟨s,loc.le,(only z yr nc) ▸ tag,yes,no⟩
  | inr j=>
   obtain ⟨ear,up,down⟩:=P.extraAt s r c j tag yes no
   rw[loc] at ear
   obtain ⟨t,tl,tt,tr,tc⟩:=ih j ear (by omega) (P.internal j (by omega) r c up down)
   exact ⟨t,by omega,tt,tr,tc⟩
structure Center (P:Net)(i:F0) where
 owner:Nat
 bound:owner≤P.last
 empty:owner<P.last → ∀z,P.signal owner (single z)=false
 early:∀h<owner,∀n,P.signal h (aL i n)=P.signal h (single n)
 own:P.S
 comp:P.atWire own=owner
 tag:P.tag own=.inl i
 allRows:∀n,aH i n → P.row own (aL i n)
 allCols:∀c,tested c → c i=false → (∃n,aH i n ∧ c n=true) → P.col own c
 privateCell:∀n,aH i n → P.required owner (aL i n) (maximal i)
def selective (P:Net)(h:Nat)(n:F0):Prop:=
 h<P.last∧P.signal h (single n)=true ∧ ∀z,shore z=shore n→P.signal h (single z)=true→z=n
lemma root_source {P:Net}{i n:F0}(C:Center P i)(adj:aH i n):
  ∃s,P.atWire s≤C.owner∧P.tag s=.inl n∧P.row s (aL i n)∧P.col s (maximal i):=by
 apply P.source C.bound (C.privateCell n adj)
 intro z on off
 rcases (Bool.or_eq_true_iff.mp on) with hi|hn
 ·have iz:z=i:=of_decide_eq_true hi;subst z;simp [maximal] at off
 ·exact of_decide_eq_true hn
lemma Center.conflict {P:Net}{i n:F0}(I:Center P i)(adj:aH i n){s:P.S}
  (loc:P.atWire s=I.owner)(r:P.row s (aL i n))(t:P.tag s=.inl n){c:X}(cT:tested c)
  (no:c i=false)(hit:∃w,aH i w ∧ c w=true)(inCol:P.col s c):False:=by
 have eq:=P.unique s I.own (aL i n) c (loc.trans I.comp.symm)
  r inCol (I.allRows n adj) (I.allCols c cT no hit)
 rw[eq,I.tag] at t
 exact bW n ((Sum.inl.inj t) ▸ adj)
end
section
open Finset
def pairFlag (x y:F0):Fin 21:=
 let a:=min x.val y.val;let b:=max x.val y.val
 Fin.ofNat 21 ((0x3331a33908400c001992f82146020004192e94d605800b4a411004200002000e85000a328060100420000008442004000914d0bcc211d7360a854401100c2e90123 >>> (5*(b*(b+1)/2+a))) &&& 31)
def remaining (n i j:F0):F0:=Fin.ofNat 14 ((((0x7411242afc0935:Nat) >>> (4*n.val)) &&& 15) ^^^ i.val ^^^ j.val)
def geomNbr (n:F0)(a:Fin 3):F0:=Fin.ofNat 14 (((0x421532643540651620310b98ca9dbacb7dc8d97a87:Nat) >>> (4*(3*n.val+a.val))) &&& 15)
theorem geomCover: ∀n i:F0,aQ n i=true∨aQ i n=true → ∃a:Fin 3,i=geomNbr n a:=by decide +kernel
theorem geomOpp: ∀n i:F0,aQ i n=true→shore i != shore n:=by decide +kernel
theorem geomAlign (n i x:F0)(ain:aQ i n=true)(sx:shore x=shore n)(ax:maximal i x=false): ∃a:Fin 3,x=geomNbr i a:=by
 apply geomCover;left
 have op:=geomOpp n i ain
 unfold maximal at ax
 cases si:shore i <;> cases sn:shore n <;> cases ix:aQ i x <;> simp_all
theorem geomSplit {P:F0→Prop}(h0:P 0)(h1:P 1)(h2:P 2)(h3:P 3)(h4:P 4)(h5:P 5)(h6:P 6)(h7:P 7)(h8:P 8)(h9:P 9)(h10:P 10)(h11:P 11)(h12:P 12)(h13:P 13):∀n,P n:=by
 intro ⟨n,hn⟩;have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5∨n=6∨n=7∨n=8∨n=9∨n=10∨n=11∨n=12∨n=13:=by omega
 rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
theorem fano_centers: ∀i j n:F0,aQ i n=true→aQ j n=true→i≠j →
  (maximal j i=false ∧ ∃x:F0,aQ i x=true∧maximal j x=true) ∧
  (∀z:F0,shore z=shore n→maximal i z=false→maximal j z=false→z=n) ∧
  (∃x:F0,shore x=shore n∧x≠n∧maximal i x=false) ∧
  (∀x y:F0,shore x=shore n→x≠n→maximal i x=false →
   shore y=shore n→y≠n→maximal j y=false →
   ∃k p l:F0,aQ k n=true∧aQ p l=true∧critical p l k=true ∧
    critical p l i=false∧critical p l j=false∧critical p l x=true∧critical p l y=true ∧
    aQ i x=true∧aQ j y=true):=by
 intro i j n ain ajn ne
 obtain ⟨a,rfl⟩:=geomCover n i (Or.inr ain)
 obtain ⟨b,rfl⟩:=geomCover n j (Or.inr ajn)
 refine ⟨?_,?_,?_,?_⟩
 rotate_left 3
 ·intro x y hx xn ax hy yn by'
  obtain ⟨u,rfl⟩:=geomAlign n _ x ain hx ax
  obtain ⟨v,rfl⟩:=geomAlign n _ y ajn hy by'
  let x:=geomNbr (geomNbr n a) u
  let y:=geomNbr (geomNbr n b) v
  let i:=geomNbr n a
  let j:=geomNbr n b
  let e:=pairFlag x y
  refine ⟨remaining n i j,(Holes.ends e).1,(Holes.ends e).2,?_,(aK ..).mpr (Holes.end_edge e),?_⟩
  ·dsimp only [x,y,i,j] at *;revert n a b u v;decide +kernel
  ·rw [←Holes.test_critical];dsimp only [e];dsimp only [x,y,i,j] at *;revert n a b u v;decide +kernel
 all_goals revert n a b;decide +kernel
lemma Center.initial_label {P:Net}{i n:F0}(C:Center P i)(adj:aH i n){s:P.S}
  (le:P.atWire s≤C.owner)(yes:P.row s (aL i n))(no:P.col s (maximal i))
  (early:P.atWire s<C.owner):
  P.signal (P.atWire s) (single n)=true ∧ P.signal (P.atWire s) (maximal i)=false:=by
 have l:=C.bound
 exact ⟨(C.early _ early n) ▸ P.rowOn s _ (by omega) yes,P.colOff s _ (by omega) no⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
theorem two_centers {P:Net}{i j n:F0}(I:Center P i)(J:Center P j)
   (ia:aH i n)(ja:aH j n)(ne:i≠j):∃h,selective P h n:=by
 classical
 have geom:=fano_centers i j n ((aK ..).mpr ia) ((aK ..).mpr ja) ne
 have geom':=fano_centers j i n ((aK ..).mpr ja) ((aK ..).mpr ia) ne.symm
 obtain ⟨s,ls,ts,rs,cs⟩:=root_source I ia
 obtain ⟨t,lt,tt,rt,ct⟩:=root_source J ja
 by_contra absent
 have absorb(h:Nat)(hh:h<P.last)(on:P.signal h (single n)=true):
     ∃x,shore x=shore n ∧ x≠n ∧ P.signal h (single x)=true:=by
   by_contra! neg
   apply absent
   refine ⟨h,hh,on,?_⟩
   intro z side pos;by_contra neq
   have hz:=neg z side neq;rw[pos] at hz;contradiction
 have sdiff:s≠t:=by
   rintro rfl
   by_cases ie:P.atWire s=I.owner
   ·by_cases je:P.atWire s=J.owner
    ·obtain ⟨hit,x,hx,xc⟩:=geom.1
     exact I.conflict ia ie rs ts (.inr ⟨j,rfl⟩) hit ⟨x,(aK ..).mp hx,xc⟩ ct
    ·have pe:=J.initial_label ja lt rt ct (by omega)
     have bi:=J.bound;have zero:=I.empty (by omega) n
     rw[←ie,pe.1] at zero;contradiction
   ·by_cases je:P.atWire s=J.owner
    ·have pe:=I.initial_label ia ls rs cs (by omega)
     have bi:=I.bound;have zero:=J.empty (by omega) n
     rw[←je,pe.1] at zero;contradiction
    ·have is:=I.initial_label ia ls rs cs (by omega)
     have js:=J.initial_label ja lt rt ct (by omega)
     have bi:=I.bound;have hb:P.atWire s<P.last:=by omega
     apply absent;refine ⟨_,hb,is.1,?_⟩
     intro z shoreZ zs
     have off(c:X)(f:P.signal (P.atWire s) c=false):c z=false:=by
       cases hz:c z
       ·rfl
       ·have hit:=P.mono _ hb z c hz zs;rw[hit] at f;contradiction
     exact geom.2.1 z shoreZ (off _ is.2) (off _ js.2)
 have choice {a:F0}(A:Center P a)(an:aH a n){s:P.S}
     (le:P.atWire s≤A.owner)(yes:P.row s (aL a n))(no:P.col s (maximal a))
     (existsAlt:∃x:F0,shore x=shore n ∧ x≠n ∧ maximal a x=false):
     ∃x:F0,shore x=shore n ∧ x≠n ∧ maximal a x=false ∧
       (P.atWire s=A.owner ∨ (P.atWire s<P.last ∧ P.signal (P.atWire s) (single x)=true)):=by
   by_cases endAt:P.atWire s=A.owner
   ·obtain ⟨x,m1,m2,m3⟩:=existsAlt;exact ⟨x,m1,m2,m3,.inl endAt⟩
   ·have info:=A.initial_label an le yes no (by omega)
    have cap:=A.bound;have hb:P.atWire s<P.last:=by omega
    obtain ⟨x,side,neq,on⟩:=absorb _ hb info.1
    have off:maximal a x=false:=by
      cases hz:maximal a x
      ·rfl
      ·have v:=P.mono _ hb x _ hz on;rw[v] at info;exact info.2
    exact ⟨x,side,neq,off,.inr ⟨hb,on⟩⟩
 obtain ⟨x,x1,x2,x3,sx⟩:=choice I ia ls rs cs geom.2.2.1
 obtain ⟨y,y1,y2,y3,ty⟩:=choice J ja lt rt ct geom'.2.2.1
 obtain ⟨k,p,l,kn,pl,ck,ci,cj,cx,cy,ix,jy⟩:=geom.2.2.2 x y x1 x2 x3 y1 y2 y3
 let c:=critical p l
 have test:tested c:=.inl ⟨p,l,(aK ..).mp pl,rfl⟩
 obtain ⟨u,_,ut,_,uc⟩:=P.source (le_refl _) (P.output k n p l ((aK ..).mp kn) ((aK ..).mp pl)) (n:=n) (by
     intro z yes no;rcases (Bool.or_eq_true_iff.mp yes) with k1|n1
     ·have zk:z=k:=of_decide_eq_true k1;subst z;rw[ck] at no;contradiction
     ·exact of_decide_eq_true n1)
 have eliminate {a:F0}(A:Center P a)(an:aH a n){s:P.S}
     (yes:P.row s (aL a n))(tag:P.tag s=.inl n){x:F0}(hit:aH a x)(xc:c x=true)(ac:c a=false)
     (step:P.atWire s=A.owner ∨ (P.atWire s<P.last ∧ P.signal (P.atWire s) (single x)=true))
     (compat:P.col s c):False:=by
   rcases step with endAt|⟨inside,on⟩
   ·exact A.conflict an endAt yes tag test ac ⟨x,hit,xc⟩ compat
   ·have yn:=P.mono _ inside x c xc on
    have yn':=P.colOff s c inside compat;rw[yn] at yn';contradiction
 rcases P.two s t u n ts tt ut sdiff with e|e
 ·exact eliminate I ia rs ts ((aK ..).mp ix) cx ci sx (e ▸ uc)
 ·exact eliminate J ja rt tt ((aK ..).mp jy) cy cj ty (e ▸ uc)
end
section
structure WeakCenter (P:Net)(i:F0) where
 owner:Nat
 bound:owner≤P.last
 comparison:∀n,aH i n → P.required owner (aL i n) (single i)
 early:∀h<owner,∀n,P.signal h (aL i n)=P.signal h (single n)
 own:P.S
 atOwner:P.atWire own=owner
 tag:P.tag own=.inl i
 allRows:∀n,aH i n → P.row own (aL i n)
 allCols:∀c,tested c → c i=false → (∃n,aH i n ∧ c n=true) → P.col own c
theorem two_ineligible {P:Net}{i j n:F0}(I:WeakCenter P i)(J:WeakCenter P j)
  (joint:I.owner=J.owner → Nonempty (Center P i) ∧ Nonempty (Center P j))
  (ia:aH i n)(ja:aH j n)(ne:i≠j):∃h<P.last,P.signal h (single n)=true:=by
 classical
 by_contra! absent
 have vanish(h:Nat)(hh:h<P.last):P.signal h (single n)=false:=by simpa using absent h hh
 have sep:I.owner≠J.owner:=by
  intro eq
  obtain ⟨⟨pi⟩,⟨pj⟩⟩:=joint eq
  obtain ⟨h,lt,on,-⟩:=two_centers pi pj ia ja ne
  rw[vanish h lt] at on;contradiction
 have terminal {a:F0}(A:WeakCenter P a)(an:aH a n):
   ∃s,P.atWire s=A.owner ∧ P.tag s=.inl n ∧ P.row s (aL a n):=by
  obtain ⟨s,le,tag,yes,no⟩:=P.source A.bound (A.comparison n an) (n:=n) (by
   intro z on off
   rcases Bool.or_eq_true_iff.mp on with haz|hnz
   ·have ze:z=a:=of_decide_eq_true haz;subst z;simp [single] at off
   ·exact of_decide_eq_true hnz)
  have eq:P.atWire s=A.owner:=by
   by_contra nz
   have cap:=A.bound;have lt:P.atWire s<A.owner:=by omega
   have hi:P.atWire s<P.last:=by omega
   have on:=P.rowOn s _ hi yes;rw[A.early _ lt n,vanish _ hi] at on;contradiction
  exact ⟨s,eq,tag,yes⟩
 obtain ⟨s,sl,ss,sr⟩:=terminal I ia
 obtain ⟨t,tl,tt,tr⟩:=terminal J ja
 have neq:s≠t:=fun eq=>sep (sl.symm.trans ((congrArg P.atWire eq).trans tl))
 have g:=fano_centers i j n ((aK ..).mpr ia) ((aK ..).mpr ja) ne
 have g':=fano_centers j i n ((aK ..).mpr ja) ((aK ..).mpr ia) ne.symm
 obtain ⟨x,x1,x2,x3⟩:=g.2.2.1
 obtain ⟨y,y1,y2,y3⟩:=g'.2.2.1
 obtain ⟨k,p,l,kn,pl,ck,ci,cj,cx,cy,ix,jy⟩:=g.2.2.2 x y x1 x2 x3 y1 y2 y3
 let c:=critical p l
 obtain ⟨u,_,ut,_,uc⟩:=P.source (le_refl _) (P.output k n p l ((aK ..).mp kn) ((aK ..).mp pl)) (n:=n) (by
   intro z yes no;rcases (Bool.or_eq_true_iff.mp yes) with k1|n1
   ·have zk:z=k:=of_decide_eq_true k1;subst z;rw[ck] at no;contradiction
   ·exact of_decide_eq_true n1)
 have block {a:F0}(A:WeakCenter P a)(an:aH a n){s:P.S}
   (loc:P.atWire s=A.owner)(tag:P.tag s=.inl n)(yes:P.row s (aL a n))
   (off:c a=false)(hit:∃w,aH a w ∧ c w=true)(no:P.col s c):False:=by
  have demand:=A.allCols c (.inl ⟨p,l,(aK ..).mp pl,rfl⟩) off hit
  have same:=P.unique s A.own _ c (loc.trans A.atOwner.symm) yes no (A.allRows n an) demand
  rw[same,A.tag] at tag
  exact bW n ((Sum.inl.inj tag) ▸ an)
 rcases P.two s t u n ss tt ut neq with eq|eq
 ·exact block I ia sl ss sr ci ⟨x,(aK ..).mp ix,cx⟩ (eq ▸ uc)
 ·exact block J ja tl tt tr cj ⟨y,(aK ..).mp jy,cy⟩ (eq ▸ uc)
end
section
def confined (P:Net)(h:Nat)(n p:F0):Prop:=
 ∀z:F0,shore z=shore n→P.signal h (single z)=true→aH p z
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
theorem mixed_geometry: ∀i j n k:F0,aQ i n=true→aQ j n=true→aQ k n=true →
  i≠j→k≠i→k≠j →
  (∀z:F0,shore z=shore n→maximal i z=false→aQ i z=true) ∧
  (∃x:F0,aQ i x=true∧x≠n) ∧
  (∃y:F0,aQ j y=true∧shore y=shore n∧aQ k y=false) ∧
  ∀x y:F0,aQ i x=true→x≠n→shore y=shore n→aQ k y=false →
   ∃p l:F0,aQ p l=true∧critical p l k=true∧critical p l i=false ∧
    critical p l x=true∧critical p l y=true∧(aQ j y=true→critical p l j=false):=by
 intro i j n k ain ajn akn ij ki kj
 obtain ⟨a,rfl⟩:=geomCover n i (Or.inr ain)
 obtain ⟨b,rfl⟩:=geomCover n j (Or.inr ajn)
 obtain ⟨c,rfl⟩:=geomCover n k (Or.inr akn)
 refine ⟨?_,?_,?_,?_⟩
 rotate_left 3
 ·intro x y ix xn sy ky
  obtain ⟨u,rfl⟩:=geomCover (geomNbr n a) x (Or.inl ix)
  let x:=geomNbr (geomNbr n a) u
  let k:=geomNbr n c
  let e:=if x=y then pairFlag k x else pairFlag x y
  refine ⟨(Holes.ends e).1,(Holes.ends e).2,(aK ..).mpr (Holes.end_edge e),?_⟩
  rw [←Holes.test_critical];dsimp only [e];dsimp only [x,k] at *;revert n a b c u y;apply geomSplit <;> decide +kernel
 all_goals revert n a b c;apply geomSplit <;> decide +kernel
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
theorem mixed_centers {P:Net}{i j n k:F0}(I:Center P i)(J:WeakCenter P j)
   (joint:I.owner=J.owner → Nonempty (Center P j))
   (ia:aH i n)(ja:aH j n)(ka:aH k n)(ne:i≠j)(ki:k≠i)(kj:k≠j):
   ∃h<P.last,P.signal h (single n)=true ∧ (confined P h n i ∨ confined P h n k):=by
 classical
 have geom:=mixed_geometry i j n k ((aK ..).mpr ia) ((aK ..).mpr ja) ((aK ..).mpr ka) ne ki kj
 by_contra absent
 have neqOwners:I.owner≠J.owner:=by
   intro o
   obtain ⟨C⟩:=joint o
   obtain ⟨h,bh,on,sel⟩:=two_centers I C ia ja ne
   exact absent ⟨h,bh,on,.inl (fun z side pos=>sel z side pos ▸ ia)⟩
 obtain ⟨s,ls,ts,rs,cs⟩:=root_source I ia
 have endI:P.atWire s=I.owner:=by
   by_contra skipE
   have info:=I.initial_label ia ls rs cs (by omega)
   have b:=I.bound;have hi:P.atWire s<P.last:=by omega
   apply absent;refine ⟨_,hi,info.1,.inl ?_⟩
   intro z side on
   apply (aK ..).mp (geom.1 z side ?_)
   cases hz:maximal i z
   ·rfl
   ·have active:=P.mono _ hi z _ hz on
    have bad:=info.2;rw[active] at bad;contradiction
 obtain ⟨t,lt,tt,rt,ct⟩:=P.source J.bound (J.comparison n ja) (n:=n) (by
   intro z on off;rcases Bool.or_eq_true_iff.mp on with v|v
   ·have ze:z=j:=of_decide_eq_true v;subst z;simp[single] at off
   ·exact of_decide_eq_true v)
 have note (before:P.atWire t<J.owner):P.atWire t<P.last ∧ P.signal (P.atWire t) (single n)=true:=by
   have b:=J.bound;have hi:P.atWire t<P.last:=by omega
   exact ⟨hi,(J.early _ before n) ▸ P.rowOn t _ hi rt⟩
 have sd:s≠t:=by
   intro eq
   have st:=congrArg P.atWire eq
   by_cases fin:P.atWire t=J.owner
   ·exact neqOwners (endI.symm.trans (st.trans fin))
   ·have y:=note (by omega)
    have bi:I.owner<P.last:=by omega
    have off:=I.empty bi n
    rw[←endI,st,y.2] at off;contradiction
 obtain ⟨x,ix,xn⟩:=geom.2.1
 have candidate:∃y,shore y=shore n ∧ aQ k y=false ∧
     ((P.atWire t=J.owner ∧ aQ j y=true) ∨
       (P.atWire t<P.last ∧ P.signal (P.atWire t) (single y)=true)):=by
   by_cases fin:P.atWire t=J.owner
   ·obtain ⟨y,fy,side,bad⟩:=geom.2.2.1
    exact ⟨y,side,bad,.inl ⟨fin,fy⟩⟩
   ·have info:=note (by omega)
    have notInside:¬confined P (P.atWire t) n k:=fun ci=>absent ⟨_,info.1,info.2,.inr ci⟩
    unfold confined at notInside
    push_neg at notInside
    obtain ⟨y,side,on,notadj⟩:=notInside
    have bad:aQ k y=false:=Bool.eq_false_iff.mpr (fun yes=>((aK ..).mp yes).elim notadj.1 notadj.2)
    exact ⟨y,side,bad,.inr ⟨info.1,on⟩⟩
 obtain ⟨y,side,bad,mode⟩:=candidate
 obtain ⟨p,l,pl,ck,ci,cx,cy,jc⟩:=geom.2.2.2 x y ix xn side bad
 let c:=critical p l
 have test:tested c:=.inl ⟨_,_,(aK ..).mp pl,rfl⟩
 obtain ⟨u,_,ut,_,uc⟩:=P.source (le_refl _) (P.output k n p l ka ((aK ..).mp pl)) (n:=n) (by
   intro z yes no;rcases Bool.or_eq_true_iff.mp yes with k1|n1
   ·have zk:z=k:=of_decide_eq_true k1;subst z;rw[ck] at no;contradiction
   ·exact of_decide_eq_true n1)
 rcases P.two s t u n ts tt ut sd with eq|eq
 ·exact I.conflict ia endI rs ts test ci ⟨x,(aK ..).mp ix,cx⟩ (eq ▸ uc)
 ·have tc:P.col t c:=eq ▸ uc
  rcases mode with ⟨en,jy⟩|⟨hi,on⟩
  ·have cc:=J.allCols c test (jc jy) ⟨y,(aK ..).mp jy,cy⟩
   have same:=P.unique t J.own _ c (en.trans J.atOwner.symm) rt tc (J.allRows n ja) cc
   rw[same,J.tag] at tt;exact bW n ((Sum.inl.inj tt) ▸ ja)
  ·have act:=P.mono _ hi y c cy on
   have notAct:=P.colOff t c hi tc;rw[act] at notAct;contradiction
end
namespace Five
open Finset
def pt (k:Fin 7):F0:=⟨k.val,by omega⟩
def ln (k:Fin 7):F0:=⟨7+k.val,by omega⟩
def pure:Finset (Fin 7):={0,1,2,3,4}
def quad:Finset (Fin 7):={0,1,2,5}
def members (t:Fin 260):Finset (Fin 7):=
 if t.val<10 then pure else if t.val<21 then quad else if t.val<53 then pure else if t.val<117 then {0,1,2,3,4,5} else if t.val<245 then univ else {0,1,2,3}
def quota (t:Fin 260):Nat:=((0x9246db6d248fff7dafdaeb67daeb66b6591fdaeb66b6591eb6591d91c6d7daeb66b6591eb6591d91c6d6b6591d91c6d591c6d46d348fdaeb66b6591eb6591d91c6d6b6591d91c6d591c6d46d348eb6591d91c6d591c6d46d348eb6d924924924924:Nat) >>> (3*t.val))%8
def safeM (t:Fin 260):Nat:=if t.val<21 then (0x274c9518748883210a0ce1a2c38c951a4c587:Nat) >>> (7*t.val) else if t.val<53 then t.val-21 else if t.val<117 then t.val-53 else if t.val<245 then t.val-117 else (0x3868b0e3050612141880808080:Nat) >>> (7*(t.val-245))
def safe (t:Fin 260)(p:Fin 7):Bool:=(safeM t).testBit p.val
def topBit (m:Nat):Nat→Nat
| 0=>m.log2
| i+1=>topBit (m-(1<<<m.log2)) i
def field (t:Fin 260)(r:Fin (quota t))(j:Nat):Fin 7:=
 let n:=topBit (((0xc78f1e3468e1a3470c18307040fffffff7ffafdefffdf8fdfba7cf7feefdbbf6e7daefcebd71f1e3c3ffefef9dfae7cddfaf6eb1faa6c9f73edd99f2e5cccf8f1c38f1a8c1fffbefcfd3eedcefdbaf54f9b346efcebd5af5aad19fcaad18f0e642fbe67f8dbaa6c9cf972e1cb86344e7c6ad2970e1c1c7921c19306140ff7effd3f3eede3fddb95cfb9a86bfcebd5af6aad19fccb918f0f282bfe67f95baa6c9cf976a1ab86a88e756cd563470c1c7941c1a306880fb76edd3b366cd3b96e85ab94a84bb566d563468d11b94681a306880ef5ebd7af563e5cd8f8cdd9978ec9bc7671e3:Nat)>>>(7*t.val))&&&127) r.val
 let g:=((0x59658638a28b:Nat)>>>(7*n))&&&127
 let u:=g&&&(if t.val<10 then 31 else if t.val<21 then 39 else if t.val<53 then 31 else if t.val<117 then 63 else if t.val<245 then 127 else 15)
 let s:=g&&&safeM t
 let a:=(if s=0 then u else s).log2
 let m:=s&&&(s-1) != 0
 let b:=topBit ((if m then s else u)-(1<<<a)) (if (0x8002040000000000000008000000000204100000008004000800204410160410000000800410580020420002041000010088041008803142080200100000008000080800204102031420004105821008080020410202002000400082080808416041020204404042000200000840204100020400000000000000000000000001800000000480000008000000000200000000000000000801200000020000000000604000080000400002000000000000000000002000000000000000004000000000000000020000000000000000000000000000020008002000:Nat).testBit (7*t.val+n) then 1 else 0)
 let k:=(g-(1<<<a)-(1<<<b)).log2
 Fin.ofNat 7 (if j=0 then (if m then 1 else if s=0 then 0 else 2) else if j=1 then n else if j=2 then a else if j=3 then b else k)
def kind (t:Fin 260)(r:Fin (quota t)):Nat:=(field t r 0).val
def n (t:Fin 260)(r:Fin (quota t)):=field t r 1
def a (t:Fin 260)(r:Fin (quota t)):=field t r 2
def b (t:Fin 260)(r:Fin (quota t)):=field t r 3
def k (t:Fin 260)(r:Fin (quota t)):=field t r 4
theorem witness_ok :∀t:Fin 260,∀r:Fin (quota t),
  a t r∈members t ∧ b t r∈members t ∧ a t r≠b t r ∧ k t r≠a t r ∧ k t r≠b t r ∧
  aQ (pt (a t r)) (ln (n t r))=true ∧ aQ (pt (b t r)) (ln (n t r))=true ∧ aQ (pt (k t r)) (ln (n t r))=true ∧
  (kind t r=0 ∨ (kind t r=1 ∧ safe t (a t r)=true ∧ safe t (b t r)=true) ∨ (kind t r=2 ∧ safe t (a t r)=true)):=by decide +kernel
def fits (t:Fin 260)(r:Fin (quota t))(s:Finset (Fin 7)):Prop:=
 n t r∈s ∧ (kind t r=0 ∨ (kind t r=1 ∧ ∀z∈s,z=n t r) ∨
  (kind t r=2 ∧ ((∀z∈s,aQ (pt (a t r)) (ln z)=true) ∨ (∀z∈s,aQ (pt (k t r)) (ln z)=true))))
def loose (t:Fin 260)(r:Fin (quota t))(z:Fin 7):Bool:=
 decide (kind t r=0 ∨ z=n t r ∨ kind t r=2 ∧ (aQ (pt (a t r)) (ln z)=true ∨ aQ (pt (k t r)) (ln z)=true))
theorem signature_unique (t:Fin 260)(r e:Fin (quota t))(s:Finset (Fin 7))(hr:fits t r s)(he:fits t e s):r=e:=by
 have small:∀t:Fin 260,∀r e:Fin (quota t),loose t r (n t e)=true → loose t e (n t r)=true → r=e:=by decide +kernel
 have hit {v:Fin (quota t)} (H:fits t v s){z}(hz:z∈s):loose t v z=true:=by
  apply decide_eq_true
  rcases H.2 with h|⟨_,h⟩|⟨h,c|c⟩
  ·exact .inl h
  ·exact .inr (.inl (h z hz))
  ·exact .inr (.inr ⟨h,.inl (c z hz)⟩)
  ·exact .inr (.inr ⟨h,.inr (c z hz)⟩)
 exact small t r e (hit hr he.1) (hit he hr.1)
set_option maxHeartbeats 0 in
theorem quad_cases:∀z:Fin 3,∀s:Finset (Fin 7),s⊆quad→4≤s.card+z.val →
  ∃t:Fin 260,members t=quad∧6≤quota t+z.val ∧ ∀v:Fin 7,safe t v=true→v∈s:=by decide +kernel
end Five
namespace Five
open Finset
def isSafe {P:Net}{i:F0}(I:WeakCenter P i):Prop:=∃C:Center P i,C.owner=I.owner
noncomputable def signature (P:Net)(h:Nat):Finset (Fin 7):=univ.filter (fun z=>P.signal h (single (ln z))=true)
set_option maxHeartbeats 800000 in
theorem case_lower (P:Net)(I:Finset (Fin 7))(A:∀x∈I,WeakCenter P (pt x))
  (joint:∀x (hx:x∈I) y (hy:y∈I),x≠y → (A x hx).owner=(A y hy).owner → isSafe (A x hx) ∧ isSafe (A y hy))
  (t:Fin 260)(config:members t=I)(liveCenters:∀x (hx:x∈I),safe t x=true → isSafe (A x hx))
  (pos:Finset Nat)(live:∀h<P.last,∀z,shore z=false → P.signal h (single z)=true → h∈pos):quota t≤pos.card:=by
 classical
 have solve (r:Fin (quota t)):∃h∈pos,fits t r (signature P h):=by
  obtain ⟨av,bv,neq,ka,kb,ia,ib,ic,which⟩:=witness_ok t r
  rw[config] at av bv
  let u:=A (a t r) av
  let v:=A (b t r) bv
  let i:=pt (a t r);let j:=pt (b t r);let l:=ln (n t r);let g:=pt (k t r)
  have an:aH i l:=(aK ..).mp ia
  have bn:aH j l:=(aK ..).mp ib
  have gn:aH g l:=(aK ..).mp ic
  have ij:i≠j:=fun eq=>neq (Fin.ext (congrArg (fun z:F0=>z.val) eq))
  have gi:g≠i:=fun eq=>ka (Fin.ext (congrArg (fun z:F0=>z.val) eq))
  have gj:g≠j:=fun eq=>kb (Fin.ext (congrArg (fun z:F0=>z.val) eq))
  have paired:u.owner=v.owner → Nonempty (Center P i) ∧ Nonempty (Center P j):=by
   intro eq
   obtain ⟨⟨c,_⟩,⟨d,_⟩⟩:=joint _ av _ bv neq eq;exact ⟨⟨c⟩,⟨d⟩⟩
  have zshore:∀z:Fin 7,shore (ln z)=false:=by decide +kernel
  have pay(h:Nat)(lim:h<P.last)(on:P.signal h (single l)=true):h∈pos:=live h lim l (zshore _) on
  have good(h:Nat)(on:P.signal h (single l)=true):n t r∈signature P h:=by simpa[signature,l] using on
  rcases which with k0|⟨k1,ax,by'⟩|⟨k2,ax⟩
  ·obtain ⟨h,lim,on⟩:=two_ineligible u v paired an bn ij
   exact ⟨h,pay h lim on,good h on,.inl k0⟩
  ·obtain ⟨c,_⟩:=liveCenters _ av ax
   obtain ⟨d,_⟩:=liveCenters _ bv by'
   obtain ⟨h,lim,on,sel⟩:=two_centers c d an bn ij
   refine ⟨h,pay h lim on,good h on,.inr (.inl ⟨k1,?_⟩)⟩
   intro z hz;have hz':P.signal h (single (ln z))=true:=(mem_filter.mp hz).2
   have eq:=sel (ln z) (by change shore (ln z)=shore (ln _);rw[zshore,zshore]) hz'
   apply Fin.ext;have e:=congrArg (fun z:F0=>z.val) eq;change 7+z.val=7+(n t r).val at e;omega
  ·obtain ⟨c,ce⟩:=liveCenters _ av ax
   have pair:c.owner=v.owner → Nonempty (Center P j):=fun he=>(paired (ce ▸ he)).2
   obtain ⟨h,lim,on,small⟩:=mixed_centers c v pair an bn gn ij gi gj
   refine ⟨h,pay h lim on,good h on,.inr (.inr ⟨k2,?_⟩)⟩
   have cv (z:Fin 7)(hz:z∈signature P h):shore (ln z)=shore l ∧ P.signal h (single (ln z))=true:=
    ⟨by change shore (ln z)=shore (ln _);rw[zshore,zshore],(mem_filter.mp hz).2⟩
   rcases small with sm|sm
   ·exact .inl (fun z hz=>(aK ..).mpr (sm _ (cv z hz).1 (cv z hz).2))
   ·exact .inr (fun z hz=>(aK ..).mpr (sm _ (cv z hz).1 (cv z hz).2))
 choose f mem good using solve
 have inject:Function.Injective f:=by
  intro r e he;apply signature_unique t r e (signature P (f r)) (good r)
  rw[he];exact good e
 have sub:univ.image f ⊆pos:=by intro h hh;obtain ⟨r,_,rfl⟩:=mem_image.mp hh;exact mem r
 have cnt:=card_le_card sub;rw[card_image_of_injective _ inject] at cnt;simpa using cnt
structure Data (P:Net)(I:Finset (Fin 7)) where
 A:∀x∈I,WeakCenter P (pt x)
 root:∀x (hx:x∈I),(A x hx).owner=P.last→isSafe (A x hx)
 joint:∀x (hx:x∈I) y (hy:y∈I),x≠y→(A x hx).owner=(A y hy).owner→isSafe (A x hx)∧isSafe (A y hy)
 empty:Finset Nat
 owners:∀x (hx:x∈I),(A x hx).owner≠P.last→(A x hx).owner∈empty
 pos:Finset Nat
 live:∀h<P.last,∀z,shore z=false→P.signal h (single z)=true→h∈pos
theorem Data.safe_card {P:Net}{I:Finset (Fin 7)}(D:Data P I):
  ∃s⊆I,I.card≤s.card+D.empty.card ∧ ∀x (hx:x∈I),x∈s→isSafe (D.A x hx):=by
 classical
 let s:=I.filter (fun x=>∃h:x∈I,isSafe (D.A x h))
 let w:=fun x=>if h:x∈I then (D.A x h).owner else 0
 have sub:s⊆I:=filter_subset ..
 have isbad {x:Fin 7}(hx:x∈I\s):¬isSafe (D.A x (mem_sdiff.mp hx).1):=by
  intro h
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).1,h⟩)
 have inj:Set.InjOn w (↑(I\s):Set (Fin 7)):=by
  intro x hx y hy eq;by_contra diff
  have xx:=(mem_sdiff.mp hx).1;have yy:=(mem_sdiff.mp hy).1
  have eq':(D.A x xx).owner=(D.A y yy).owner:=by simpa [w,xx,yy] using eq
  exact isbad hx (D.joint x xx y yy diff eq').1
 have sub':(I\s).image w⊆D.empty:=by
  intro h hh;obtain ⟨x,hx,rfl⟩:=mem_image.mp hh;have xx:=(mem_sdiff.mp hx).1
  simpa [w,xx] using D.owners x xx (fun k=>isbad hx (D.root x xx k))
 have small:=card_le_card sub';rw[card_image_of_injOn inj] at small
 have sum:=Finset.card_sdiff_add_card_eq_card sub
 refine ⟨s,sub,by omega,?_⟩
 intro x _ hx;exact (mem_filter.mp hx).2.choose_spec
theorem quadrangle_impossible {P:Net}(D:Data P quad)(z:Fin 3)(eb:D.empty.card≤z.val)
  (budget:D.pos.card+z.val≤5):False:=by
 obtain ⟨s,sub,h,act⟩:=D.safe_card
 have card:quad.card=4:=by decide +kernel
 obtain ⟨t,e,q,available⟩:=quad_cases z s sub (by omega)
 have req:=case_lower P quad D.A D.joint t e (fun v h a=>act v h (available v a)) D.pos D.live
 omega
end Five
end Selective
namespace Holes.Physical
section
open Finset Surplus
noncomputable section
abbrev core (D:aJ) (b:F0→Nat) := pre D (classify D b) (aO 14 D)
abbrev rest (D:aJ)(b:F0→Nat):=saved D (classify D b)
abbrev rootTerm (D:aJ)(b:F0→Nat):=priorityMain D (classify D b)
abbrev rootNode (D:aJ) (b:F0→Nat) := (PNode.output (D:=D) (b:=b))
abbrev simAt (D:aJ)(b:F0→Nat)(x:F0→Bool):=sim D (classify D b) x
def evaluate (D:aJ)(b:F0→Nat)(t:Term)(x:F0→Bool):Bool:=t.eval x (simAt D b x)
private theorem fiber_size (P:Term)(z:Producer):Fintype.card {i:P.Occ // P.tag i=z}=P.count z:=by
 classical
 rw [Fintype.card_subtype,card_filter,Term.tag_count]
noncomputable def shuffle (t u:Term)(ct:∀z,t.count z=u.count z):t.Occ≃u.Occ:=
 let f:=fun z=>Fintype.equivOfCardEq (show Fintype.card {i:t.Occ // t.tag i=z}=
  Fintype.card {i:u.Occ // u.tag i=z} by rw [fiber_size,fiber_size,ct])
 (Equiv.sigmaFiberEquiv t.tag).symm.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv u.tag))
theorem shuffle_tag (t u:Term)(ct:∀z,t.count z=u.count z)(i:t.Occ):
  u.tag (shuffle t u ct i)=t.tag i:=by
 let z:=t.tag i
 let e:{j:t.Occ // t.tag j=z}≃{j:u.Occ // u.tag j=z}:=Fintype.equivOfCardEq
  (by rw [fiber_size,fiber_size,ct])
 exact (e ⟨i,rfl⟩).property
def rot (D:aJ)(b:F0→Nat):(rootNode D b).Occ≃(rootTerm D b).Occ:=
 shuffle (block D (classify D b) D.length) _ (fun z=>by rw [priorityMain_count];simp [block])
theorem rot_tag (D:aJ)(b:F0→Nat)(i:(rootNode D b).Occ):
  (rootTerm D b).tag (rot D b i)=((rootNode D b).lift i).produces:=shuffle_tag _ _ _ _
def row {D:aJ} {b:F0→Nat} (x:F0→Bool) : (n:PNode D b)→n.Occ→Bool
 | .output,i=>(rootTerm D b).mask true x (simAt D b x) (rot D b i)
 | .produced j k,i=>((PNode.produced j k).lift i).mask true x
 | .copied t k,i=>((PNode.copied t k).lift i).mask true x
def col {D:aJ} {b:F0→Nat} (x:F0→Bool) : (n:PNode D b)→n.Occ→Bool
 | .output,i=>extendedColumn (core D b) (rest D b) x (simAt D b x) ((rootNode D b).value x) (rot D b i)
 | .produced j k,i=>((PNode.produced j k).lift i).mask false x
 | .copied t k,i=>((PNode.copied t k).lift i).mask false x
theorem root_eq (D:aJ)(b:F0→Nat)(x:F0→Bool):evaluate D b (rootTerm D b) x=(rootNode D b).value x:=by
 simp [evaluate,simAt,priorityMain_eval,PNode.value,table,block]
theorem root_sum (D:aJ)(b:F0→Nat)(r c:F0→Bool):
  (∑i:(rootNode D b).Occ,if row r _ i && col c _ i then 1 else 0)=
  (if (rootNode D b).value c then
    (if evaluate D b (core D b) r && !evaluate D b (core D b) c then 1 else 0)
   else (if (rootNode D b).value r then 1 else 0):Nat):=by
 let P:=core D b
 let R:=rest D b
 let A:=simAt D b r
 let B:=simAt D b c
 let e:=rot D b
 let ext:=(rootNode D b).value c
 let f:(rootTerm D b).Occ→Nat:=fun i=>
  if (Term.gate false P R).mask true r A i && extendedColumn P R c B ext i then 1 else 0
 change (∑i:(rootNode D b).Occ,f (e i))=_
 rw [Equiv.sum_comp e f]
 cases ex:(rootNode D b).value c with
 | false=>
  have ce:evaluate D b (rootTerm D b) c=false:=(root_eq D b c).trans ex
  change (∑i:(rootTerm D b).Occ,f i)=_
  simp only [f,ext,ex,extendedColumn,Bool.false_eq_true,ite_false]
  refine (Term.interval (.gate false P R) r c A B).trans ?_
  change (if evaluate D b (rootTerm D b) r && !evaluate D b (rootTerm D b) c then 1 else 0)=_
  rw [ce,root_eq];simp
 | true=>
  change (∑i:P.Occ⊕R.Occ,f i)=_
  rw [Fintype.sum_sum_type]
  simp only [f,ext,ex,extendedColumn,ite_true,Term.mask,Sum.elim_inl,Sum.elim_inr,beq_false,
   bne_iff_ne,Bool.true_eq,Bool.not_eq_true,Bool.not_false,Bool.and_true,Bool.true_or,
   Bool.and_false,Bool.false_eq_true,ite_false,sum_const_zero,add_zero,Term.interval]
  simp only [show (true != false)=true from rfl,Bool.true_or,Bool.and_true]
  exact Term.interval P r c A B
theorem sum_le {D:aJ} (h:a9 14 D) {b:F0→Nat} (n:PNode D b) (r c:F0→Bool) :
  (∑i:n.Occ,if row r n i && col c n i then 1 else 0)≤1 := by
 cases n with
 | output=>rw [root_sum];split <;> split <;> decide
 | produced j k=>change (∑i:(PNode.produced j k).Occ,_)≤1;rw [show
   (∑i:(PNode.produced (D:=D) (b:=b) j k).Occ,if row r _ i && col c _ i then 1 else 0)=_ from
   PNode.cover h (.produced j k) r c];split <;> decide
 | copied t k=>rw [show
   (∑i:(PNode.copied (D:=D) (b:=b) t k).Occ,if row r _ i && col c _ i then 1 else 0)=_ from
   PNode.cover h (.copied t k) r c];split <;> decide
theorem some_rowcol {D:aJ}{b:F0→Nat}(n:PNode D b)(r c:F0→Bool)
  (eq:(∑i:n.Occ,if row r n i && col c n i then 1 else 0)=1):
  ∃i:n.Occ,row r n i=true∧col c n i=true:=by
 classical
 have cp:0<(univ.filter (fun i:n.Occ=>row r n i=true∧col c n i=true)).card:=by
  rw [card_filter];simp only [←Bool.and_eq_true];omega
 obtain ⟨s,hs⟩:=card_pos.mp cp
 exact ⟨s,(mem_filter.mp hs).2⟩
theorem uniq {D:aJ}(h:a9 14 D){b:F0→Nat}(n:PNode D b)(r c:F0→Bool)(i j:n.Occ)
  (ri:row r n i=true)(ci:col c n i=true)(rj:row r n j=true)(cj:col c n j=true):i=j:=by
 classical
 let S:=univ.filter (fun i:n.Occ=>row r n i=true∧col c n i=true)
 have sz:S.card≤1:=by simpa only [S,card_filter,←Bool.and_eq_true] using sum_le h n r c
 exact (card_le_one.mp sz) i (mem_filter.mpr ⟨mem_univ _,ri,ci⟩) j (mem_filter.mpr ⟨mem_univ _,rj,cj⟩)
theorem payload {D:aJ} (h:a9 14 D) {b:F0→Nat} (hb:dz 14 D b) (n:PNode D b) (i:n.Occ)
  (r c:F0→Bool) (ri:row r n i=true) (ci:col c n i=true) :
  signal D (classify D b) r ((n.lift i).token h hb).1=true ∧
  signal D (classify D b) c ((n.lift i).token h hb).1=false := by
 cases n with
 | output=>
  have a:=Term.supports (rootTerm D b) true r (simAt D b r) _ ri
  have d:=extendedColumn_supports (core D b) (rest D b) c (simAt D b c) _ _ ci
  change Sum.elim c _ ((rootTerm D b).tag (rot D b i))=false at d
  rw [rot_tag] at a d
  exact ⟨a,d⟩
 | produced j k | copied j k=>exact ⟨PSlot.supports h hb _ true _ ri,PSlot.supports h hb _ false _ ci⟩
end
end
section
open Finset Surplus
noncomputable section
variable {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}(pos:Ticket D b≃Fin q)
abbrev Ordering (pos:Ticket D b≃Fin q):Prop:=∀u v,before (ticketKey u) (ticketKey v) ↔ pos u<pos v
def index (n:PNode D b):Nat:=((hosts h hb pos).symm n).val
def read (k:Nat)(x:F0→Bool):Bool:=
 if lt:k<q then (ticketNode h hb (pos.symm ⟨k,lt⟩)).value x else (rootNode D b).value x
def tag (s:Cell D b):F0⊕Nat:=
 ((s.1.lift s.2).name h hb).map id (fun t=>(pos t).val)
theorem index_root:index h hb pos (rootNode D b)=q:=by
 have eq:(hosts h hb pos).symm (rootNode D b)=Fin.last q:=(hosts h hb pos).symm_apply_eq.mpr (index_last h hb pos).symm
 exact congrArg Fin.val eq
theorem index_ticket (t:Ticket D b):index h hb pos (ticketNode h hb t)=(pos t).val:=by
 exact congrArg Fin.val ((hosts h hb pos).symm_apply_eq.mpr (host_feature h hb pos t).symm)
theorem index_le (n:PNode D b):index h hb pos n≤q:=by
 have:=((hosts h hb pos).symm n).isLt;unfold index;omega
theorem index_inj:Function.Injective (index h hb pos):=fun _ _ e=>(hosts h hb pos).symm.injective (Fin.ext e)
theorem read_index (n:PNode D b)(x:F0→Bool):read h hb pos (index h hb pos n) x=n.value x:=by
 rcases node_listed h hb n with root|⟨t,rfl⟩
 ·rw [root,index_root];simp [read]
 ·rw [index_ticket];simp [read,(pos t).isLt]
theorem read_feature (t:Ticket D b)(x:F0→Bool):read h hb pos (pos t).val x=(ticketNode h hb t).value x:=by
 simp [read,(pos t).isLt]
theorem raw_name (s:Cell D b)(z:F0):
  tag h hb pos s=.inl z↔(s.1.lift s.2).name h hb=.inl z:=by
 cases ne:(s.1.lift s.2).name h hb <;> simp [tag,ne]
theorem feature_name (s:Cell D b)(k:Nat)(m:tag h hb pos s=.inr k):
  ∃t:Ticket D b,(s.1.lift s.2).name h hb=.inr t∧(pos t).val=k:=by
 cases ne:(s.1.lift s.2).name h hb with
 | inl v=>simp [tag,ne] at m
 | inr t=>exact ⟨t,rfl,by simpa [tag,ne] using m⟩
theorem read_payload {s:Cell D b}{t:Ticket D b}(named:(s.1.lift s.2).name h hb=.inr t)(x:F0→Bool):
  read h hb pos (pos t).val x=signal D (classify D b) x ((s.1.lift s.2).token h hb).1:=by
 rw [read_feature,ticket_value,←PSlot.name_spec,named];rfl
theorem earlier (ord:Ordering pos)(s:Cell D b)(t:Ticket D b)(named:(s.1.lift s.2).name h hb=.inr t):
  (pos t).val < index h hb pos s.1:=by
 let u:=s.1.lift s.2
 have id:(portID h hb pos s).1=Fin.natAdd 14 (pos t):=by change labels pos (u.name h hb)=_;rw[named,labels_feature]
 let j:Fin 2:=(portID h hb pos s).2
 have eq:portID h hb pos s=(Fin.natAdd 14 (pos t),j):=Prod.ext id rfl
 have compiled:=compiled_cell h hb pos s
 have on:=compiled.1
 rw [eq] at on
 have lt:=earlier_port h hb pos ord (pos t) j on
 rw [←eq,compiled.2.1] at lt
 exact lt
include h in
theorem inner_yes (n:PNode D b)(nr:n≠rootNode D b)(i:n.Occ)(x:F0→Bool)(on:row x n i=true):
  n.value x=true:=by
 cases n with
 | output=>exact (nr rfl).elim
 | produced j k | copied j k=>exact PNode.mask_value h _ i true _ on
include h in
theorem inner_no (n:PNode D b)(nr:n≠rootNode D b)(i:n.Occ)(x:F0→Bool)(on:col x n i=true):
  n.value x=false:=by
 cases n with
 | output=>exact (nr rfl).elim
 | produced j k | copied j k=>exact PNode.mask_value h _ i false _ on
def req (k:Nat)(r c:F0→Bool):Prop:=∃s:Cell D b,index h hb pos s.1=k∧row r s.1 s.2=true∧col c s.1 s.2=true
theorem inner_hit (n:PNode D b)(nr:n≠rootNode D b)(i:n.Occ)(r c:F0→Bool)
  (ri:(n.lift i).mask true r=true)(ci:(n.lift i).mask false c=true):row r n i=true∧col c n i=true:=by
 cases n with
 | output=>exact (nr rfl).elim
 | produced _ _ | copied _ _=>exact ⟨ri,ci⟩
theorem internal_req (k:Nat)(lt:k<q)(r c:F0→Bool)
  (yes:read h hb pos k r=true)(no:read h hb pos k c=false):req h hb pos k r c:=by
 let t:=pos.symm ⟨k,lt⟩
 let n:=ticketNode h hb t
 have ix:index h hb pos n=k:=by simp [n,t,index_ticket]
 have R:=read_index h hb pos n r
 have C:=read_index h hb pos n c
 rw [ix,yes] at R;rw [ix,no] at C
 obtain ⟨i,⟨ri,ci⟩,_⟩:=local_unique h n r c R.symm C.symm
 exact ⟨⟨n,i⟩,ix,inner_hit n (ticket_proper h hb t) i r c ri ci⟩
theorem root_req {r c:F0→Bool}
  (suff:((rootNode D b).value r=true∧(rootNode D b).value c=false) ∨
   (evaluate D b (core D b) r=true∧evaluate D b (core D b) c=false)):
  req h hb pos q r c:=by
 suffices hn:∃i:(rootNode D b).Occ,row r _ i=true∧col c _ i=true by
  obtain ⟨i,ri,ci⟩:=hn
  exact ⟨⟨rootNode D b,i⟩,index_root h hb pos,ri,ci⟩
 apply some_rowcol;rw [root_sum]
 rcases suff with ⟨yes,no⟩|⟨yes,no⟩
 ·simp [yes,no]
 ·have mainOn:(rootNode D b).value r=true:=by
   rw [←root_eq];change ((evaluate D b (core D b) r) || _)=true;rw [yes];rfl
  cases (rootNode D b).value c <;> simp [mainOn,yes,no]
theorem tag_two_aux (s t:Cell D b)(n:F0)(st:tag h hb pos s=.inl n)(tt:tag h hb pos t=.inl n)
  (prt:(portID h hb pos s).2=(portID h hb pos t).2):s=t:=by
 apply portID_inj h hb pos
 have sn:=(raw_name h hb pos _ _).mp st
 have tn:=(raw_name h hb pos _ _).mp tt
 apply Prod.ext _ prt
 change labels pos ((s.1.lift s.2).name h hb)=labels pos ((t.1.lift t.2).name h hb)
 rw [sn,tn]
def net (hD:be D) (ord:Ordering pos) : Selective.Net where
 S:=Cell D b
 last:=q
 atWire:=fun s=>index h hb pos s.1
 tag:=tag h hb pos
 signal:=read h hb pos
 row:=fun s x=>row x s.1 s.2=true
 col:=fun s x=>col x s.1 s.2=true
 required:=req h hb pos
 cover:=fun _ _ _ hh=>hh
 unique:=by
  rintro ⟨n,i⟩ ⟨m,j⟩ r c e ri ci rj cj
  have same:=index_inj h hb pos e
  change n=m at same;subst m
  rw [uniq h n r c i j ri ci rj cj]
 rawAt:=by
  intro s r c z tag0 ri ci
  have nm:=(raw_name h hb pos _ _).mp tag0
  have both:=payload h hb s.1 s.2 r c ri ci
  rw [←PSlot.name_spec,nm] at both;exact both
 extraAt:=by
  intro s r c k tg ri ci
  obtain ⟨t,named,rfl⟩:=feature_name h hb pos s k tg
  have both:=payload h hb s.1 s.2 r c ri ci
  exact ⟨earlier h hb pos ord s t named,(read_payload h hb pos named r).trans both.1,
   (read_payload h hb pos named c).trans both.2⟩
 internal:=internal_req h hb pos
 rowOn:=by
  intro s r hi yr;rw [read_index]
  apply inner_yes h _ _ _ _ yr
  rintro e;rw [e,index_root] at hi;exact Nat.lt_irrefl _ hi
 colOff:=by
  intro s c hi nc;rw [read_index]
  apply inner_no h _ _ _ _ nc
  rintro e;rw [e,index_root] at hi;exact Nat.lt_irrefl _ hi
 mono:=by
  intro k hk z c cz on
  simp only [read,hk,dite_true] at on ⊢
  apply ticket_mono h hb _ _ _ _ on
  intro i mem;have iz:i=z:=by simpa [single] using mem
  simpa [iz] using cz
 output:=by
  intro k n p l kn pl
  apply root_req h hb pos
  left
  simpa only [rootNode,PNode.value,table,block,lt_irrefl,ite_false] using
   And.intro (main_positive h hD (usual hb) k n kn) (main_negative h hD (usual hb) p l pl)
 two:=by
  intro s t u n ss tt uu neq
  have alt:∀x y z:Fin 2,x≠y→z=x ∨ z=y:=by decide
  have diff:(portID h hb pos s).2≠(portID h hb pos t).2:=fun eq=>neq (tag_two_aux h hb pos _ _ n ss tt eq)
  exact (alt _ _ (portID h hb pos u).2 diff).imp
   (tag_two_aux h hb pos _ _ n uu ss) (tag_two_aux h hb pos _ _ n uu tt)
end
end
section
open Finset Surplus
noncomputable section
variable {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}(pos:Ticket D b≃Fin q)
variable (ord:Ordering pos)
theorem raw_tag {v:F0}(iv:v∉aW 14 D){u:Slot D (classify D b)}{s:Cell D b}
  (co:s.1.lift s.2=.original u)(tg:u.tag=.inl v):tag h hb pos s=.inl v:=by
 apply (raw_name h hb pos s v).mpr
 apply Name.injective h hb
 rw [PSlot.name_spec,co]
 exact (PSlot.ineligible_literal h hb iv _).mpr ⟨u,rfl,tg⟩
theorem raw_unique {v:F0}(iv:v∉aW 14 D){s t:Cell D b}
  (ss:tag h hb pos s=.inl v)(tt:tag h hb pos t=.inl v):s=t:=by
 apply tag_two_aux h hb pos _ _ v ss tt
 change port ((s.1.lift s.2).reader h hb)=port ((t.1.lift t.2).reader h hb)
 rw [PSlot.ineligible_port h hb _ iv ((raw_name h hb pos _ _).mp ss),
   PSlot.ineligible_port h hb _ iv ((raw_name h hb pos _ _).mp tt)]
theorem owner_key {u:Slot D (classify D b)}{s:Cell D b}(co:s.1.lift s.2=.original u):
  s.1.key=(14+u.1.val,0):=by rw [←PNode.ownership s.1 s.2,co];rfl
theorem root_iff {u:Slot D (classify D b)}{s:Cell D b}(co:s.1.lift s.2=.original u):
  index h hb pos s.1=q↔u.1.val=D.length:=by
 have key:=owner_key co
 constructor
 ·intro ix
  have ne:s.1=rootNode D b:=index_inj h hb pos (ix.trans (index_root h hb pos).symm)
  rw [ne] at key;have k:=congrArg Prod.fst key;change 14+D.length=14+u.1.val at k;omega
 ·intro eq
  have ne:s.1=rootNode D b:=PNode.key_inj h hb (by rw [key,eq];rfl)
  rw [ne,index_root]
theorem internal_value {u:Slot D (classify D b)}{s:Cell D b}(co:s.1.lift s.2=.original u)
  (small:u.1.val<D.length)(x:F0→Bool):read h hb pos (index h hb pos s.1) x=
  sim D (classify D b) x (14+u.1.val):=by
 rw [read_index];have e:=owner_key co
 cases kind:s.1 with
 | output=>rw [kind] at e;have ee:=congrArg Prod.fst e;change 14+D.length=14+u.1.val at ee;omega
 | copied t nz=>rw [kind] at e;have ee:=congrArg Prod.snd e;change t.val.2=0 at ee;omega
 | produced j m=>
  rw [kind] at e
  have ee:=congrArg Prod.fst e
  change 14+j.val=14+u.1.val at ee
  change sim D _ x (14+j.val)=_
  rw [ee]
include ord in
include h hD hb pos ord in
theorem prior_imp {v:F0}(iv:v∉aW 14 D){s:Cell D b}(tg:tag h hb pos s=.inl v)
  (a d:Input)(only:∀z,z≠v→a z=true→d z=true)(k:Nat)(lt:k < index h hb pos s.1)
  (yes:read h hb pos k a=true):read h hb pos k d=true:=by
 let P:=net h hb pos hD ord
 have lo:k<P.last:=lt_of_lt_of_le lt (index_le h hb pos _)
 by_contra no
 obtain ⟨t,tk,tt,_,_⟩:=P.source (n:=v) lo.le (P.internal k lo _ _ yes (Bool.eq_false_iff.mpr no))
  (fun z up down=>by by_contra zv;rw[only z zv up] at down;contradiction)
 have eq:=raw_unique h hb pos iv tt tg
 rw[eq] at tk
 exact (not_lt_of_ge tk) lt
include h hD hb pos ord in
set_option maxHeartbeats 0 in
theorem physicalOriginal {v:F0}(iv:v∉aW 14 D):∃u:Slot D (classify D b),u.tag=.inl v:=by
 let P:=net h hb pos hD ord
 obtain ⟨n,vn,_⟩:=GateLowerBound._B.nc v 0
 obtain ⟨p,l,pl,hit⟩:=all_critical_cover n
 obtain ⟨s,_,tg,_,_⟩:=P.source (le_refl P.last) (P.output _ _ _ _ ((aK ..).mp vn) pl)
  (n:=v) (fun z on off=>by
   by_contra other
   have zn:z=n:=by simpa[aL,other] using on
   rw[zn,hit] at off;contradiction)
 have named:=(raw_name h hb pos s v).mp tg
 have lit:=(PSlot.name_spec h hb (s.1.lift s.2));rw[named] at lit
 obtain ⟨u,_,ut⟩:=(PSlot.ineligible_literal h hb iv _).mp lit.symm
 exact ⟨u,ut⟩
include hD ord in
theorem prior_value {v:F0}(iv:v∉aW 14 D){s:Cell D b}(tg:tag h hb pos s=.inl v)
  (a d:F0→Bool)(same:∀z,z≠v→a z=d z)(k:Nat)(lt:k < index h hb pos s.1):
  read h hb pos k a=read h hb pos k d:=by
 apply Bool.eq_iff_iff.mpr
 constructor
 ·apply prior_imp h hD hb pos ord iv tg a d _ k lt
  intro z ne;rw [same z ne];exact id
 ·apply prior_imp h hD hb pos ord iv tg d a _ k lt
  intro z ne;rw [same z ne];exact id
include hD in
theorem protected_required {v n:F0}(iv:v∉aW 14 D){u:Slot D (classify D b)}
  (tg:u.tag=.inl v)(last:u.1.val=D.length)(vn:aH v n)(c:F0→Bool)(negative:¬eA c):
  req h hb pos q (aL v n) c:=by
 exact root_req h hb pos (Or.inr ⟨protected_row_pure_root h hD hb iv (slot_main_chain h hD hb iv last tg) vn,
  rootRejectsIndependent h hD hb c negative⟩)
end
end
end Holes.Physical
namespace Holes
open Finset Surplus
lemma unique_block_count {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){v:F0}(non:v∉aW 14 D)
  {j k:Nat}(hj:j≤D.length)(hk:k≤D.length)
  (pos:0<(block D (classify D b) j).count (.inl v))(pos':0<(block D (classify D b) k).count (.inl v)):j=k:=by
 by_contra ne
 let f:=fun w=>(block D (classify D b) w).count (.inl v)
 have sub:({j,k}:Finset Nat)⊆range (D.length+1):=by
  intro w hw;rcases mem_insert.mp hw with rfl|a
  ·exact mem_range.mpr (by omega)
  ·rw[mem_singleton] at a;exact mem_range.mpr (by omega)
 have le:=sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _=>Nat.zero_le _)
 rw[sum_pair ne] at le
 have total:=blocks_count D (classify D b) (.inl v);change (∑w∈range (D.length+1),f w)=_ at total
 have sparse:=ineligible_cap h hb non
 change 0<f j at pos;change 0<f k at pos';omega
theorem slot_internal_chain {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){v:F0}
  (non:v∉aW 14 D){s:Slot D (classify D b)}(internal:s.1.val<D.length)(tag:s.tag=.inl v):
  classify D b (14+s.1.val)=.extra ∧ aU 14 D v.val (14+s.1.val) ∧ O 14 D (14+s.1.val)=∅:=by
 have cs:=Term.tag_pos (block D (classify D b) s.1.val) s.2
 change 0<(block D (classify D b) s.1.val).count s.tag at cs;rw[tag] at cs
 rcases cr bn h (bl hD) (cl.mpr non) with chain|⟨w,chain,fan,empty⟩
 ·have own:=chain_raw_occurs h.1 b chain
  have co:0<(block D (classify D b) D.length).count (.inl v):=by
   simp only[block,lt_irrefl,ite_false,main,merge_count];omega
  have eq:=unique_block_count h hb non internal.le (le_refl _) cs co;omega
 ·have lo:14≤w:=by
   by_contra! raw
   let z:F0:=⟨w,raw⟩
   have op:O 14 D w={z}:=du D z
   rw[op] at empty;exact Finset.singleton_ne_empty _ empty
  have inner:w<aO 14 D:=by have:=ew h.1 (show 1≤aS D w by omega);unfold aO;omega
  have mode:classify D b w=.extra:=by
   apply (is_extra ..).2
   refine ⟨lo,inner,fan,?_⟩
   rintro ⟨z,hz,rfl⟩;rw[(hb z hz).2.1] at empty;exact Finset.singleton_ne_empty _ empty
  have cw:=chain_raw_occurs h.1 b chain
  let j:=w-14
  have hj:j<D.length:=by unfold j aO at *;omega
  have eq:14+j=w:=by dsimp[j];omega
  have cb:0<(block D (classify D b) j).count (.inl v):=by simpa only [block,hj,ite_true,eq,mode,definition] using cw
  have same:=unique_block_count h hb non internal.le hj.le cs cb
  rw[same,eq];exact ⟨mode,chain,empty⟩
lemma chain_prefix_split {D:aJ}(h:a9 14 D){v:F0}{w u:Nat}(chain:aU 14 D v.val w)
  (early:u<w)(fan:2≤aS D u)(n:F0):val D (aL v n) u=val D (single n) u:=by
 by_contra ne
 have reach:=dt (fun _ _ e=>e.1) (gt h.1 (aL v n) (single n) v (fun k kv=>by simp[aL,single,kv]) u ne)
 rcases gj h.1 chain reach with after|⟨before,_⟩
 ·have :=bV h.1 (fun _ _ e=>e) after;omega
 ·rcases cH before with eq|⟨c,ec,_⟩
  ·omega
  ·have :=ec.2;omega
lemma sim_exact_on_chain {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){v:F0}(non:v∉aW 14 D)
  {w:Nat}(chain:aU 14 D v.val w)(n:F0)(bound:w<14+D.length):
  sim D (classify D b) (aL v n) w=val D (aL v n) w:=by
 let x:=aL v n
 let m:=classify D b
 have resetEq (u:Nat)(hu:u<w)(z:F0)(hz:m u=.label z):x z=val D x u:=by
  obtain ⟨el,bw,_⟩:=classified_label hz
  have fan:2≤aS D u:=bw ▸ (hb z el).1
  have sz:=chain_prefix_split h chain hu fan n
  have oz:O 14 D u={z}:=bw ▸ (hb z el).2.1
  have nz:val D (single n) u=decide (n=z):=by
   have sp:=bD (D:=D) (v:=n) (w:=u)
   rw[oz,mem_singleton] at sp
   by_cases iz:n=z
   ·rw[sp.mp iz];simp[iz]
   ·have nn:val D (single n) u=false:=Bool.eq_false_iff.mpr (fun hh=>iz (sp.mpr hh));simp[iz,nn]
  have zv:z≠v:=fun eq=>non (eq ▸ el)
  change aL v n z=val D (aL v n) u
  rw[sz,nz];simp [aL,zv,eq_comm]
 have same (t:Nat)(tt:t≤w):sim D m x t=val D x t:=by
  induction t using Nat.strong_induction_on with
  | _ t ih=>
   by_cases raw:t<14
   ·let z:F0:=⟨t,raw⟩
    rw[show sim D m x t=x z from sim_raw D m x z,ck D x t raw]
   ·obtain ⟨j,rfl⟩:∃j,t=14+j:=⟨t-14,by omega⟩
    have hj:j<D.length:=by omega
    have sh:=h.1 j hj
    have get (u:Nat)(hu:u<14+j):reset (m u) x (sim D m x u)=val D x u:=by
     cases k:m u with
     | pass | extra=>exact ih u hu (by omega)
     | label z=>exact resetEq u (by omega) z k
    rw[sim_gate h.1 m x j hj,cu h.1 x j hj,get _ sh.1,get _ sh.2.1]
 exact same w (le_refl _)
theorem slot_internal_values {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){v:F0}
  (non:v∉aW 14 D){s:Slot D (classify D b)}(internal:s.1.val<D.length)(tag:s.tag=.inl v):
  let value:=fun x=>sim D (classify D b) x (14+s.1.val)
  (∀z:F0,value (single z)=false) ∧ (∀n:F0,aH v n → value (aL v n)=true) ∧
  ∀c:F0→Bool,¬cN HG c → (∃n,aH v n ∧ c n=true) → value c=false:=by
 obtain ⟨_,chain,empty⟩:=slot_internal_chain h hD hb non internal tag
 let w:=14+s.1.val
 have bound:w<14+D.length:=by dsimp[w];omega
 refine ⟨?_,?_,?_⟩
 ·intro z
  change sim D (classify D b) (single z) w=false
  rw[sim_single h.1 (usual hb) z _ bound]
  exact Bool.eq_false_iff.mpr (fun on=>by have mem:=bD.mpr on;rw[empty] at mem;exact nE _ mem)
 ·intro n adj
  change sim D (classify D b) (aL v n) (14+s.1.val)=true
  rw[sim_exact_on_chain h hb non chain n bound]
  have neg:=go bn n
  have pos:cN HG (bs v (single n)):=⟨v,n,adj,by simp[bs],by simp[bs,single]⟩
  exact (gc h.1 (bl hD) (single n) v w (c9 h.1 chain) neg pos).2
 ·intro c neg ⟨n,adj,on⟩
  have pos:cN HG (bs v c):=⟨v,n,adj,by simp[bs],by simp[bs,on]⟩
  have off:val D c w=false:=(gc h.1 (bl hD) c v w (c9 h.1 chain) neg pos).1
  exact Bool.eq_false_iff.mpr (fun active=>by have yes:=sim_le h.1 (usual hb) c w bound active;rw[off] at yes;contradiction)
set_option maxHeartbeats 800000 in
theorem tested_independent {c:Selective.X}(ct:Selective.tested c):¬cN HG c:=by
 rcases ct with ⟨p,l,h,rfl⟩|⟨i,rfl⟩
 ·exact (criticalFacts p l h).1
 ·have all:∀ i x y:F0,Selective.maximal i x=true→Selective.maximal i y=true→aQ x y=false:=by decide +kernel
  rintro ⟨x,y,xy,h1,h2⟩
  have a:=all i x y h1 h2;rw[(aK ..).mpr xy] at a;contradiction
end Holes
namespace Selective.Five
open Finset
structure OwnerView (P:Net)(i:F0) where
 site:P.S
 tag:P.tag site=.inl i
 unique:∀s,P.tag s=.inl i → s=site
 bound:P.atWire site≤P.last
 early:∀h<P.atWire site,∀n,P.signal h (aL i n)=P.signal h (single n)
 empty:P.atWire site<P.last → ∀z,P.signal (P.atWire site) (single z)=false
 comparison:∀n,aH i n → P.required (P.atWire site) (aL i n) (single i)
 hit:∀n,aH i n → ∀c,tested c → (∃k,aH i k ∧ c k=true) → P.required (P.atWire site) (aL i n) c
 root:P.atWire site=P.last → ∀n,aH i n → P.required (P.atWire site) (aL i n) (maximal i)
theorem OwnerView.rectangle {P:Net}{i n:F0}(V:OwnerView P i)(adj:aH i n)
  {c:X}(ct:tested c)(on:c n=true):
  P.row V.site (aL i n) ∧ P.col V.site c:=by
 obtain ⟨s,_,tag,row,col⟩:=P.source V.bound (V.hit n adj c ct ⟨n,adj,on⟩) (n:=i) (by
  intro z yes no
  rcases Bool.or_eq_true_iff.mp yes with a|b
  ·exact of_decide_eq_true a
  ·have eq:z=n:=of_decide_eq_true b;subst z;rw[on] at no;contradiction)
 exact V.unique s tag ▸ And.intro row col
def OwnerView.weak {P:Net}{i:F0}(V:OwnerView P i):WeakCenter P i where
 owner:=P.atWire V.site
 bound:=V.bound
 comparison:=V.comparison
 early:=V.early
 own:=V.site
 atOwner:=rfl
 tag:=V.tag
 allRows:=fun n hn=>(V.rectangle hn (.inr ⟨n,rfl⟩) (by simp[maximal])).1
 allCols:=by
  rintro c ct _ ⟨n,adj,on⟩
  exact (V.rectangle adj ct on).2
def OwnerView.strong {P:Net}{i:F0}(V:OwnerView P i)
  (priv:∀n,aH i n → P.required (P.atWire V.site) (aL i n) (maximal i)):Center P i where
 owner:=P.atWire V.site
 bound:=V.bound
 empty:=V.empty
 early:=V.early
 own:=V.site
 comp:=rfl
 tag:=V.tag
 allRows:=V.weak.allRows
 allCols:=V.weak.allCols
 privateCell:=priv
lemma OwnerView.shared {P:Net}{i j n:F0}(A:OwnerView P i)(B:OwnerView P j)
  (an:aH i n)(bn:aH j n)(ne:i≠j)(eq:P.atWire A.site=P.atWire B.site):isSafe A.weak:=by
 by_cases last:P.atWire A.site=P.last
 ·exact ⟨A.strong (A.root last),rfl⟩
 have cap:=A.bound
 have int:P.atWire A.site<P.last:=by omega
 have edge:=(fano_centers j i n ((aK ..).mpr bn) ((aK ..).mpr an) ne.symm).1
 obtain ⟨off,k,adj,hit⟩:=edge
 have offCol:=B.weak.allCols (maximal i) (.inr ⟨i,rfl⟩) off ⟨k,(aK ..).mp adj,hit⟩
 have bOff:=P.colOff B.site (maximal i) (eq ▸ int) offCol
 refine ⟨A.strong (fun n' hn'=>P.internal _ int _ _ (P.rowOn A.site _ int (A.weak.allRows n' hn')) (eq.symm ▸ bOff)),rfl⟩
noncomputable def emptySet (P:Net):Finset Nat:=by
 classical
 exact (range P.last).filter (fun h=>∀z,P.signal h (single z)=false)
noncomputable def makeData {P:Net}{I:Finset (Fin 7)}(V:∀x∈I,OwnerView P (pt x)):Data P I where
 A:=fun x hx=>(V x hx).weak
 root:=fun x hx last=>⟨(V x hx).strong ((V x hx).root last),rfl⟩
 joint:=by
  intro x hx y hy ne eq
  have common:∀x y:Fin 7,∃n:F0,aQ (pt x) n=true ∧ aQ (pt y) n=true:=by decide +kernel
  obtain ⟨n,an,bn⟩:=common x y
  have ij:pt x≠pt y:=fun e=>ne (Fin.ext (congrArg (fun z:F0=>z.val) e))
  exact ⟨(V x hx).shared (V y hy) ((aK ..).mp an) ((aK ..).mp bn) ij eq,
   (V y hy).shared (V x hx) ((aK ..).mp bn) ((aK ..).mp an) ij.symm eq.symm⟩
 empty:=emptySet P
 owners:=by
  intro x hx hi
  have b:=(V x hx).bound
  change P.atWire (V x hx).site≠P.last at hi
  have lt:P.atWire (V x hx).site<P.last:=by omega
  exact mem_filter.mpr ⟨mem_range.mpr lt,(V x hx).empty lt⟩
 pos:=range P.last \ emptySet P
 live:=by
  intro h hh z _ active
  apply mem_sdiff.mpr;refine ⟨mem_range.mpr hh,?_⟩
  intro mem
  have empty:=(mem_filter.mp mem).2 z
  rw[empty] at active;contradiction
theorem makeData_budget {P:Net}{I:Finset (Fin 7)}(V:∀x∈I,OwnerView P (pt x)):
  (makeData V).pos.card+(makeData V).empty.card=P.last:=by
 change (range P.last \ emptySet P).card+(emptySet P).card=P.last
 have sub:emptySet P⊆range P.last:=filter_subset ..
 rw[card_sdiff_add_card_eq_card sub,card_range]
end Selective.Five
namespace Holes.Physical
section
open Finset Surplus Selective Selective.Five
noncomputable section
variable {D:aJ}(h:a9 14 D){b:F0→Nat}(hb:dz 14 D b){q:Nat}(pos:Ticket D b≃Fin q)
variable (hD:be D)(ord:Ordering pos)
theorem countEmpty : (emptySet (net h hb pos hD ord)).card=bu 14 D:=by
 classical
 let E:=univ.filter (fun t:Ticket D b=>∀z:F0,(ticketNode h hb t).value (single z)=false)
 let f:Ticket D b→Nat:=fun t=>(pos t).val
 have inject:Function.Injective f:=fun _ _ eq=>pos.injective (Fin.ext eq)
 have eq:E.image f=emptySet (net h hb pos hD ord):=by
  ext k
  constructor
  ·rintro inc
   obtain ⟨t,ok,rfl⟩:=mem_image.mp inc
   refine mem_filter.mpr ⟨mem_range.mpr (pos t).isLt,?_⟩
   intro z
   change read h hb pos (pos t).val (single z)=false
   rw[read_feature]
   exact (mem_filter.mp ok).2 z
  ·intro inc
   have facts:=mem_filter.mp inc
   have lt:k<q:=mem_range.mp facts.1
   let t:=pos.symm ⟨k,lt⟩
   have ft:f t=k:=congrArg Fin.val (pos.apply_symm_apply ⟨k,lt⟩)
   refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,ft⟩
   intro z
   rw[←read_feature h hb pos]
   have rr:read h hb pos k (single z)=false:=facts.2 z
   change read h hb pos (f t) (single z)=false
   rw[ft];exact rr
 rw[←eq,card_image_of_injective _ inject]
 exact exact_empty h hb
end
end
section
open Finset Surplus Selective Selective.Five
noncomputable section
variable {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}(pos:Ticket D b≃Fin q)
variable (ord:Ordering pos)
set_option maxHeartbeats 800000 in
theorem hasView {v:F0} (iv:v∉aW 14 D):Nonempty (OwnerView (net h hb pos hD ord) v):=by
 obtain ⟨u,ut⟩:=physicalOriginal h hD hb pos ord iv
 obtain ⟨s,co⟩:=original_cell u
 have tg:=raw_tag h hb pos iv co ut
 let owner:=index h hb pos s.1
 have cap:owner≤q:=index_le h hb pos _
 have inner (ne:owner≠q):u.1.val<D.length:=by
   have bound:u.1.val<D.length+1:=u.1.isLt
   have diff:u.1.val≠D.length:=fun e=>ne ((root_iff h hb pos co).mpr e)
   omega
 have std {n:F0}{c:X}(adj:aH v n)(neg:¬cN HG c)(lt:owner=q):req h hb pos owner (aL v n) c:=by
   rw[lt]
   apply protected_required h hD hb pos iv ut ((root_iff h hb pos co).mp lt) adj
   exact fun good=>neg ((f5 c).mp good)
 have actual (lt:owner≠q): (∀z:F0,read h hb pos owner (single z)=false) ∧
     (∀n:F0,aH v n → read h hb pos owner (aL v n)=true) ∧
     ∀c:X,¬cN HG c → (∃n,aH v n ∧ c n=true) → read h hb pos owner c=false:=by
   have off:=slot_internal_values h hD hb iv (inner lt) ut
   refine ⟨fun z=>(internal_value h hb pos co (inner lt) _).trans (off.1 z),
     fun n adj=>(internal_value h hb pos co (inner lt) _).trans (off.2.1 n adj),
     fun c neg hit=>(internal_value h hb pos co (inner lt) _).trans (off.2.2 c neg hit)⟩
 refine ⟨⟨s,tg,fun t tt=>raw_unique h hb pos iv tt tg,cap,?_,?_,?_,?_,?_⟩⟩
 ·intro k lt n
  exact prior_value h hD hb pos ord iv tg (aL v n) (single n) (fun z zv=>by simp[aL,single,zv]) k lt
 ·intro lt
  exact (actual (ne_of_lt lt)).1
 ·intro n adj
  by_cases last:owner=q
  ·exact std adj (go bn v) last
  ·have lower:owner<q:=by omega
   exact internal_req h hb pos _ lower _ _ ((actual last).2.1 n adj) ((actual last).1 v)
 ·intro n adj c ct hit
  have neg:=tested_independent ct
  by_cases last:owner=q
  ·exact std adj neg last
  ·have lower:owner<q:=by omega
   exact internal_req h hb pos _ lower _ _ ((actual last).2.1 n adj) ((actual last).2.2 c neg hit)
 ·intro eq n adj
  exact std adj (tested_independent (.inr ⟨v,rfl⟩)) eq
include h hD in
theorem actualData (size:D.length=27)(I:Finset (Fin 7))(inc:∀x∈I,pt x∈aN 14 D):
  ∃P:Net,∃A:Data P I,A.empty.card=bu 14 D∧A.pos.card+A.empty.card=(aN 14 D).card:=by
 obtain ⟨b,hb⟩:=dB bn h.1 (bl hD)
 obtain ⟨pos,ord⟩:=ordered_features h size hb
 let P:=net h hb pos hD ord
 let V:∀x∈I,OwnerView P (pt x):=fun x hx=>Classical.choice (hasView h hD hb pos ord (cl.mp (inc x hx)))
 exact ⟨P,makeData V,countEmpty h hb pos hD ord,makeData_budget V⟩
end
end
end Holes.Physical
end Fano
end
section
namespace Fano.Selective.ShoreCaps
open Finset Five
abbrev pt:=Five.pt
def family (i:Fin 3):Finset (Fin 7):=
 if i=0 then {0,1,2,3,4} else if i=1 then {0,1,2,3,4,5} else univ
def pick (i:Fin 3)(s:Finset (Fin 7)):Fin 260:=
 Fin.ofNat 260 ((if i=0 then 21 else if i=1 then 53 else 117) + ∑ x∈s,2^x.val)
set_option maxHeartbeats 0 in
theorem selection: ∀(i:Fin 3)(s:Finset (Fin 7)),s⊆family i →
  let t:=pick i s
  Five.members t=family i∧(∀v:Fin 7,Five.safe t v=true→v∈s) ∧
   (s.card<Five.quota t∨(i=2∧Five.quota t=7)):=by decide +kernel
theorem bound {P:Net}(i:Fin 3)(D:Five.Data P (family i))
  (budget:D.pos.card+D.empty.card=(family i).card):i=2∧D.empty.card=0:=by
 obtain ⟨s,sub,cover,active⟩:=D.safe_card
 obtain ⟨config,inside,size⟩:=selection i s sub
 have needed:=Five.case_lower P (family i) D.A D.joint _ config (fun v hv yes=>active v hv (inside v yes)) D.pos D.live
 rcases size with small | ⟨id,q⟩
 ·omega
 ·have all:(family i).card=7:=by rw [id];decide
  exact ⟨id,by omega⟩
theorem physical {D:aJ}(h:a9 14 D)(hc:be D)(size:D.length=27)(i:Fin 3)
  (inc:∀x∈family i,pt x∈aN 14 D)(count:(aN 14 D).card=(family i).card):
  i=2∧bu 14 D=0:=by
 obtain ⟨P,A,ct,total⟩:=Holes.Physical.actualData h hc size (family i) inc
 obtain ⟨j,hz⟩:=bound i A (total.trans count)
 exact ⟨j,ct ▸ hz⟩
end Fano.Selective.ShoreCaps
end
namespace GateLowerBound
section
open Finset
theorem pureShoreElim {D:Dag} (hd:ai 14 D) (hc:_B.aq D) (len:D.length=27)
   (eq:aa 14 D=({0,1,2,3,4}:o)) : False := by
 have h:=Fano.Selective.ShoreCaps.physical hd hc len 0
   (by change ∀ x ∈ Fano.Selective.ShoreCaps.family 0, Fano.Selective.Five.pt x ∈ aa 14 D
       rw [eq];decide) (by change (aa 14 D).card=_; rw [eq];decide)
 exact (by decide : (0:Fin 3)≠2) h.1
theorem shoreIneligibleBound {D:Dag} (hd:ai 14 D) (hc:_B.aq D) (len:D.length=27)
   (marks:marksAt D (bH 14 D)) : (aa 14 D).card≤5 := by
 by_contra large
 have cover:=_B.fo hd hc
 obtain ⟨E,he,ce,el,_,_,ez,eligible,can⟩:=_B.nV hd hc ((_B.i6 D).mp cover) (Finset.card_pos.mp (by omega))
 have total:=aV 14 D
 have total':=aV 14 E
 have size:E.length=27:=el.trans len
 rcases _B.mN _ can with seven|six|five|four|three|two|one
 · have h:=Fano.Selective.ShoreCaps.physical he ce size 2
     (by change ∀ x ∈ Fano.Selective.ShoreCaps.family 2, Fano.Selective.Five.pt x ∈ aa 14 E
         rw [seven.2];decide) (by change (aa 14 E).card=_; rw [seven.2];decide)
   have zeroE:bL 14 E=0:=h.2
   have zero:bL 14 D=0:=ez ▸ zeroE
   have e:_B.aO (0:O) 7:=by decide
   obtain ⟨u,uz,uv,uo,ur⟩:=marks false
   obtain ⟨w,wz,wv,wo,wr⟩:=marks true
   obtain ⟨a,ha,haf⟩:=forcedMarkedBranch hd hc ur 7 0 (Or.symm e) uz uv uo
   obtain ⟨b,hb,hbf⟩:=forcedMarkedBranch hd hc wr 0 7 e wz wv wo
   rcases sevenIneligibleEdge hd hc (by omega) 0 7 e with iv|iv
   · have:=_B.po hd hc zero iv a ha;omega
   · have:=_B.po hd hc zero iv b hb;omega
 · have h:=Fano.Selective.ShoreCaps.physical he ce size 1
     (by change ∀ x ∈ Fano.Selective.ShoreCaps.family 1, Fano.Selective.Five.pt x ∈ aa 14 E
         rw [six.2];decide) (by change (aa 14 E).card=_; rw [six.2];decide)
   exact (by decide : (1:Fin 3)≠2) h.1
 all_goals omega
end
section
open Finset PEqualNP.CircuitLowerBounds
theorem canonicalDagOfCircuit {C:Circuit}(hl:layout C)(hc:computes C)(hs:C.size≤27)
  (hw: ∀ s:Bool,∃ w:ℕ→ℕ,w (zeroInput s)=0∧w (oneInput s)≤1 ∧
   2≤w C.output∧weightRules C w):
  ∃ E:Dag,ai 14 E∧_B.aq E∧E.length=27∧aa 14 E∈finiteFamily:=by
 obtain ⟨D,hd,len,cd,wd⟩:=normalizedWeightedDag hl hc hs hw
 have le:=shoreIneligibleBound hd cd len wd
 by_cases em:aa 14 D = ∅
 ·exact ⟨D,hd,cd,len,by rw [em]; decide⟩
 ·have ind:=(_B.i6 D).1 (_B.fo hd cd)
  obtain ⟨E,he,ce,el,_,_,_,eligible,can⟩:=_B.nV hd cd ind (Finset.nonempty_iff_ne_empty.mpr em)
  have s:=aV 14 D
  have t:=aV 14 E
  exact ⟨E,he,ce,el.trans len,canonicalFamily can (by omega)⟩
end
end GateLowerBound
section
namespace Fano.Holes.Slots
open Finset
def OneDifference (v:F0)(r:Fin 35)(c:Fin 56):Prop:=
 ∀z:F0,z≠v→testInput (rowTest r) z=true→testInput c z=true
theorem disjoint {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T)
  {p s:Port q}{r:Fin 35}{c:Fin 56}(hp:T.host p=T.host s)
  (pr:T.row p r=true)(pc:T.col p c=true)(sr:T.row s r=true)(sc:T.col s c=true):p=s:=by
 have yes:=(V.rowSound p r pr).2.1
 have no:=(V.colSound p c pc).2.1
 obtain ⟨a,_,uniq⟩:=V.coverage _ r c yes no
 exact (uniq p ⟨rfl,pr,pc⟩).trans (uniq s ⟨hp.symm,sr,sc⟩).symm
theorem row_union_of {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T)(source:q=0∨I.Nonempty)
  (h:Fin (q+1))(r:Fin 35)(yes:T.value h (rowTest r)=true):
  ∃p:Port q,T.host p=h∧T.row p r=true:=by
 have existsOff:∃c:Fin 56,T.value h c=false:=by
  by_cases last:h.val=q
  ·have e:h=Fin.last q:=Fin.ext last
   exact ⟨singletonTest 0,by rw [e,V.output];decide⟩
  ·let f:Fin q:=⟨h.val,by have:=h.isLt;omega⟩
   have same:h=f.castSucc:=Fin.ext rfl
   obtain ⟨v,hv⟩:=source.resolve_left (by have:=f.isLt;omega)
   exact ⟨singletonTest v,same ▸ V.noIneligibleSingleton v hv f⟩
 obtain ⟨c,co⟩:=existsOff
 obtain ⟨p,cond,_⟩:=V.coverage h r c yes co
 exact ⟨p,cond.1,cond.2.1⟩
theorem initial_raw {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T)
  (r:Fin 35)(c:Fin 56)(lim:Fin (q+1))
  (yes:T.value lim (rowTest r)=true)(no:T.value lim c=false):
  ∃v:F0,∃j:Fin 2,(T.host (Fin.castAdd q v,j)).val≤lim.val ∧
   T.row (Fin.castAdd q v,j) r=true∧T.col (Fin.castAdd q v,j) c=true:=by
 classical
 let fall:=univ.filter (fun h:Fin (q+1)=>T.value h (rowTest r)=true∧T.value h c=false)
 have lm:lim∈fall:=mem_filter.mpr ⟨mem_univ _,yes,no⟩
 let h:=fall.min' ⟨_,lm⟩
 have hm:h∈fall:=min'_mem _ _
 obtain ⟨_,hr,hc⟩:=mem_filter.mp hm
 have small:h≤lim:=min'_le _ _ lm
 obtain ⟨⟨z,j⟩,covered,_⟩:=V.coverage h r c hr hc
 obtain ⟨owner,row,col⟩:=covered
 induction z using Fin.addCases with
 | left v=>exact ⟨v,j,owner ▸ small,row,col⟩
 | right f=>
  have ri:=V.rowSound _ _ row
  have ci:=V.colSound _ _ col
  have active:T.value f.castSucc (rowTest r)=true:=by simpa [Tables.literal] using ri.2.2
  have inactive:T.value f.castSucc c=false:=by simpa [Tables.literal] using ci.2.2
  have fm:f.castSucc∈fall:=mem_filter.mpr ⟨mem_univ _,active,inactive⟩
  have bound:h≤f.castSucc:=min'_le _ _ fm
  have before:=V.earlier f j ri.1
  rw [owner] at before
  have same:f.castSucc.val=f.val:=rfl
  omega
theorem raw_demand {q E:Nat} {I:Finset F0} {T:Tables q} (V:Valid I E T)
  (v:F0) (r:Fin 35) (c:Fin 56) (diff:OneDifference v r c)
  (rowFlag:35≤(rowTest r).val) (neg:c.val<35) :
  ∃j:Fin 2,T.row (Fin.castAdd q v,j) r=true ∧ T.col (Fin.castAdd q v,j) c=true := by
 have ro:T.value (Fin.last q) (rowTest r)=true:=by rw [V.output];simp [rowFlag]
 have co:T.value (Fin.last q) c=false:=by rw [V.output];simp [Nat.not_le.mpr neg]
 obtain ⟨u,j,_,ur,uc⟩:=initial_raw V r c _ ro co
 have ia:testInput (rowTest r) u=true:=by simpa [Tables.literal] using (V.rowSound _ _ ur).2.2
 have ib:testInput c u=false:=by simpa [Tables.literal] using (V.colSound _ _ uc).2.2
 have eq:u=v:=by by_contra ne;have forced:=diff u ne ia;rw [ib] at forced;contradiction
 exact eq ▸ ⟨j,ur,uc⟩
end Fano.Holes.Slots
end
section
namespace Fano.Holes.Slots
open Finset
def eff {q:Nat}(T:Tables q)(p:Port q):Fin (q+1):=
 if T.live p then T.host p else Fin.last q
def swapBit {q:Nat}(T:Tables q)(z:Fin (14+q)):=decide (eff T (z,1)<eff T (z,0))
def flip (j:Fin 2):Fin 2:=if j=0 then 1 else 0
def perm {q:Nat}(T:Tables q)(p:Port q):Port q:=
 (p.1,if swapBit T p.1 then flip p.2 else p.2)
theorem perm_inv {q:Nat}(T:Tables q)(p:Port q):perm T (perm T p)=p:=by
 obtain ⟨z,j⟩:=p;fin_cases j <;> cases e:swapBit T z <;> simp [perm,e,flip]
def ordered {q:Nat}(T:Tables q):Tables q:=
 {value:=T.value,host:=fun p=>eff T (perm T p),live:=fun p=>T.live (perm T p),
  row:=fun p=>T.row (perm T p),col:=fun p=>T.col (perm T p)}
theorem sorted_host {q:Nat}(T:Tables q)(z:Fin (14+q)):
  (ordered T).host (z,0)≤(ordered T).host (z,1):=by
 by_cases lt:eff T (z,1)<eff T (z,0)
 ·simpa [ordered,perm,swapBit,lt,flip] using lt.le
 ·simpa [ordered,perm,swapBit,lt,flip] using le_of_not_gt lt
theorem eff_unique {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T)(z:F0)(hz:z∈I):
  eff T (Fin.castAdd q z,0)=T.host (Fin.castAdd q z,0) ∧
  ∀j:Fin 2,perm T (Fin.castAdd q z,j)=(Fin.castAdd q z,j):=by
 have on:=(V.located z hz).1
 have off:=V.onePort z hz
 have bound:T.host (Fin.castAdd q z,0)≤Fin.last q:=Fin.le_last _
 constructor
 ·simp [eff,on]
 ·intro j;simp [perm,swapBit,eff,on,off,not_lt_of_ge bound]
theorem ordered_valid {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T):
  Valid I E (ordered T):=by
 refine ⟨V.output,V.monotone,V.emptyCount,V.noIneligibleSingleton,?_,?_,?_,?_,?_,?_⟩
 ·intro h r c yes no
  obtain ⟨p,hit,uniq⟩:=V.coverage h r c yes no
  have live:=(V.rowSound p r hit.2.1).1
  refine ⟨perm T p,?_,?_⟩
  ·simp only [ordered,perm_inv,eff,live,ite_true,hit.1,hit.2.1,hit.2.2,and_self]
  ·intro u cond
   obtain ⟨host,row,col⟩:=cond
   change T.row (perm T u) r=true at row
   have on:=(V.rowSound _ _ row).1
   change eff T (perm T u)=h at host
   simp [eff,on] at host
   have same:=uniq (perm T u) ⟨host,row,col⟩
   exact (perm_inv T u).symm.trans (congrArg (perm T) same)
 ·intro p r row
  have k:=V.rowSound (perm T p) r row
  exact ⟨k.1,by simpa [ordered,eff,k.1] using k.2.1,k.2.2⟩
 ·intro p c col
  have k:=V.colSound (perm T p) c col
  exact ⟨k.1,by simpa [ordered,eff,k.1] using k.2.1,k.2.2⟩
 ·intro f j on
  let p:=perm T (Fin.natAdd 14 f,j)
  have active:T.live p=true:=on
  have k:=V.earlier f p.2 active
  have pe:(Fin.natAdd 14 f,p.2)=p:=by apply Prod.ext <;> rfl
  rw [pe] at k
  change f.val<(eff T p).val
  simpa [eff,active] using k
 ·intro v hv
  change T.live (perm T (Fin.castAdd q v,1))=false
  rw [(eff_unique V v hv).2];exact V.onePort v hv
 ·intro v hv
  simpa only [ordered,(eff_unique V v hv).2,(eff_unique V v hv).1] using V.located v hv
theorem feature_location_allowed {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T)
  (f:Fin q)(j:Fin 2):f.val<((ordered T).host (Fin.natAdd 14 f,j)).val:=by
 let p:=perm T (Fin.natAdd 14 f,j)
 change f.val<(eff T p).val
 cases on:T.live p
 ·simp [eff,on,f.isLt]
 ·have k:=V.earlier f p.2 on
  have pe:(Fin.natAdd 14 f,p.2)=p:=by apply Prod.ext <;> rfl
  rw [pe] at k
  simpa [eff,on] using k
end Fano.Holes.Slots
end
section
namespace Fano.Holes.Slots
inductive Atom (q:Nat) where
| truth | value (h:Fin (q+1))(m:Fin 56)
| loc (p:Port q)(h:Fin (q+1))
| row (p:Port q)(r:Fin 35) | col (p:Port q)(m:Fin 56)
| rowAt (p:Port q)(h:Fin (q+1))(r:Fin 35)
| owns (p:Port q)(h:Fin (q+1))(r:Fin 35)(m:Fin 56)
deriving DecidableEq,Repr
inductive Schema (q:Nat) where
| truth
| andIntro (a:Atom q) | andLeft (a:Atom q) | andRight (a:Atom q)
| featureIneligible (f:Fin q)(v:F0) | featureMonotone (f:Fin q)(a d:Fin 56)
| exactlyLoc (p:Port q) | locExclusive (p:Port q)(h g:Fin (q+1))
| uniqueEarlier (v:F0)(h:Fin (q+1))(f:Fin q)(a d:Fin 56)
| uniqueProtectedCrit (v:F0)(h:Fin (q+1))(e:Fin 21)
| uniqueProtectedSingleton (v:F0)(h:Fin (q+1))(z:F0)
| slotOrder (z:Fin (14+q))(h g:Fin (q+1))
| featureRowPolarity (f:Fin q)(j:Fin 2)(r:Fin 35)
| featureColPolarity (f:Fin q)(j:Fin 2)(c:Fin 56)
| rawDemand (v:F0)(r:Fin 35)(c:Fin 56)(k:Fin 4)
| blockColPolarity (p:Port q)(h:Fin (q+1))(c:Fin 56)
| blockRowPolarity (p:Port q)(h:Fin (q+1))(r:Fin 35)
| uniqueCellForce (v:F0)(h:Fin (q+1))(c:Fin 56)
| rowUnion (h:Fin (q+1))(r:Fin 35)
| cellCover (h:Fin (q+1))(r:Fin 35)(c:Fin 56)
| cellDisjoint (h:Fin (q+1))(r:Fin 35)(c:Fin 56)(p s:Port q)
| prefixRaw (h:Fin (q+1))(r:Fin 35)(c:Fin 56)
deriving DecidableEq,Repr
abbrev Literal (q:Nat):=Bool × Atom q
def pos {q:Nat}(a:Atom q):Literal q:=(true,a)
def neg {q:Nat}(a:Atom q):Literal q:=(false,a)
def constL {q:Nat}(b:Bool):Literal q:=(b,.truth)
def inel {q:Nat} (I:Finset F0) (z:Fin (14+q)) : Bool :=
 Fin.addCases (fun v=>decide (v∈I)) (fun _=>false) z
def portOK {q:Nat}(I:Finset F0)(p:Port q):Bool:=!(inel I p.1) || p.2==0
def hostOK {q:Nat} (z:Fin (14+q)) (h:Fin (q+1)) : Bool :=
 Fin.addCases (fun _=>true) (fun f=>decide (f.val<h.val)) z
def onlyRoot {q:Nat} (z:Fin (14+q)) : Bool :=
 Fin.addCases (fun _=>decide (q=0)) (fun f=>decide (f.val+1=q)) z
def rawOn {q:Nat} (z:Fin (14+q)) (c:Fin 56) (feature:Bool) : Bool :=
 Fin.addCases (fun v=>testInput c v) (fun _=>feature) z
def nval {q:Nat}(h:Fin (q+1))(c:Fin 56):Literal q:=
 if h.val=q then constL (decide (35≤c.val)) else pos (.value h c)
def nloc {q:Nat}(I:Finset F0)(p:Port q)(h:Fin (q+1)):Literal q:=
 if !(portOK I p && hostOK p.1 h) then constL false else
 if onlyRoot p.1 then constL true else pos (.loc p h)
def nrow {q:Nat}(I:Finset F0)(p:Port q)(r:Fin 35):Literal q:=
 if !(portOK I p && rawOn p.1 (rowTest r) true) then constL false else
 if inel I p.1 then constL (decide (r.val<21)) else pos (.row p r)
def ncol {q:Nat}(I:Finset F0)(p:Port q)(c:Fin 56):Literal q:=
 if !(portOK I p) || rawOn p.1 c false then constL false else pos (.col p c)
def nAnd {q:Nat}(x y:Literal q)(a:Atom q):Literal q:=
 if x=constL false || y=constL false then constL false else
 if x=constL true then y else if y=constL true then x else pos a
def nrb {q:Nat} (I:Finset F0) (p:Port q) (h:Fin (q+1)) (r:Fin 35) : Literal q:=
 nAnd (nrow I p r) (nloc I p h) (.rowAt p h r)
def norm {q:Nat} (I:Finset F0) : Atom q→Literal q
 | .truth => constL true | .value h c=>nval h c | .loc p h=>nloc I p h
 | .row p r=>nrow I p r | .col p c=>ncol I p c | .rowAt p h r=>nrb I p h r
 | .owns p h r c=>nAnd (nrb I p h r) (ncol I p c) (.owns p h r c)
def normLit {q:Nat}(I:Finset F0)(l:Literal q):Literal q:=
 let n:=norm I l.2
 (l.1==n.1,n.2)
def compact {q:Nat}(I:Finset F0)(ls:List (Literal q)):List (Literal q):=
 let a:=ls.map (normLit I)
 if constL true∈a then [constL true] else a.filter (fun l=>l != constL false)
def keepLit {q}:Literal q→Option (List (Literal q))→Option (List (Literal q))
| (false,.truth),rest=>rest
| (true,.truth),_=>none
| l,rest=>rest.map (l::·)
def fastCompact {q}(I:Finset (Fin 14))(ls:List (Literal q)):List (Literal q):=
 ((ls.map (normLit I)).foldr keepLit (some [])).getD [constL true]
theorem keepLit_spec {q}(p:Literal q)(r):keepLit p r=if p=constL true then none else if p=constL false then r else r.map (p::·):=by
 rcases p with ⟨b,a⟩; cases a <;> cases b <;> rfl
theorem keepFold {q}(ps:List (Literal q)):ps.foldr keepLit (some [])=(if constL true∈ps then none else some (ps.filter (· != constL false))):=by
 induction ps with
 | nil=>rfl
 | cons p ps ih=>
  simp only [List.foldr_cons,keepLit_spec,ih,List.mem_cons]
  by_cases t:p=constL true
  · subst p;simp
  by_cases f:p=constL false
  · subst p;by_cases h:constL true∈ps <;> simp [h,t,Ne.symm t]
  by_cases h:constL true∈ps <;> simp [t,f,h,Ne.symm t]
theorem fastCompact_eq {q}(I:Finset (Fin 14))(ls:List (Literal q)):fastCompact I ls=compact I ls:=by
 unfold fastCompact compact
 rw [keepFold]
 by_cases h:constL true∈ls.map (normLit I) <;> simp [h]
def allPorts (q:Nat):List (Port q):=
 (List.finRange (14+q)).flatMap (fun z=>(List.finRange 2).map (fun j=>(z,j)))
def children {q:Nat}:Atom q→Atom q × Atom q
 | .rowAt p h r=>(.row p r,.loc p h) | .owns p h r c=>(.rowAt p h r,.col p c)
 | _=>(.truth,.truth)
def asAnd {q:Nat}:Atom q→Bool
 | .rowAt .. | .owns ..=>true | _=>false
def rawList (r:Fin 35):List (Fin 14):=if hr:r.val<21 then
 let e:=ends ⟨r.val,hr⟩
 [e.1,e.2]
 else [⟨r.val-21,by have:=r.isLt;omega⟩]
def copies {q}(z:Fin (14+q)):List (Port q):=[(z,0),(z,1)]
def rawPorts (q:Nat)(vs:List (Fin 14)):List (Port q):=vs.flatMap (fun v=>copies (Fin.castAdd q v))
def featurePorts (q:Nat):List (Port q):=(List.finRange q).flatMap (fun f=>copies (Fin.natAdd 14 f))
def rowAllowed {q:Nat}(r:Fin 35):List (Port q):=rawPorts q (rawList r) ++ featurePorts q
def cellRaw (q:Nat)(r:Fin 35)(c:Fin 56):List (Port q):=rawPorts q ((rawList r).filter (fun v=> !(testInput c v)))
theorem rawList_of : ∀(r:Fin 35)(v:Fin 14),testInput (rowTest r) v=true → v∈rawList r := by decide +kernel
theorem copy_mem {q z}(j:Fin 2):(z,j)∈@copies q z := by
 have cases : j=0 ∨ j=1 := by omega
 rcases cases with h|h <;> simp [copies,h]
theorem raw_mem {q}(vs:List (Fin 14)){v}(j:Fin 2)(h:v∈vs):(Fin.castAdd q v,j)∈rawPorts q vs :=
 List.mem_flatMap.mpr ⟨v,h,copy_mem j⟩
theorem feature_mem {q}(f:Fin q)(j:Fin 2):(Fin.natAdd 14 f,j)∈featurePorts q :=
 List.mem_flatMap.mpr ⟨f,List.mem_finRange f,copy_mem j⟩
theorem raw_row_mem {q E I T}(W:@Valid q I E T){v:Fin 14}{j r}
 (rp:T.row (Fin.castAdd q v,j) r=true) : v∈rawList r :=
 rawList_of r v (by simpa [Tables.literal] using (W.rowSound _ _ rp).2.2)
theorem raw_cell_mem {q E I T}(W:@Valid q I E T){v:Fin 14}{j r c}
 (rp:T.row (Fin.castAdd q v,j) r=true)(cp:T.col (Fin.castAdd q v,j) c=true) :
 (Fin.castAdd q v,j)∈cellRaw q r c := by
 apply raw_mem _ _
 apply List.mem_filter.mpr
 refine ⟨raw_row_mem W rp,?_⟩
 have no:testInput c v=false:=by simpa [Tables.literal] using (W.colSound _ _ cp).2.2
 simp [no]
theorem row_mem {q E I T}(W:@Valid q I E T){p:Port q}{r}(rp:T.row p r=true):p∈rowAllowed r := by
 rcases p with ⟨z,j⟩
 revert rp
 refine Fin.addCases (motive:=fun z=>T.row (z,j) r=true → (z,j)∈rowAllowed r) (fun v h=>?_) (fun f _=>?_) z
 · exact List.mem_append_left _ (raw_mem _ j (raw_row_mem W h))
 · exact List.mem_append_right _ (feature_mem f j)
theorem cell_mem {q E I T}(W:@Valid q I E T){p:Port q}{r c}(rp:T.row p r=true)(cp:T.col p c=true):
 p∈cellRaw q r c++featurePorts q := by
 rcases p with ⟨z,j⟩
 revert rp cp
 refine Fin.addCases (motive:=fun z=>T.row (z,j) r=true → T.col (z,j) c=true → (z,j)∈cellRaw q r c++featurePorts q)
  (fun v h k=>?_) (fun f _ _=>?_) z
 · exact List.mem_append_left _ (raw_cell_mem W h k)
 · exact List.mem_append_right _ (feature_mem f j)
def rawClause {q:Nat}(I:Finset F0):Schema q→ List (Literal q)
| .truth=>[pos .truth]
| .andIntro a=>[neg (children a).1,neg (children a).2,pos a]
| .andLeft a=>[neg a,pos (children a).1]
| .andRight a=>[neg a,pos (children a).2]
| .featureIneligible f v=>[neg (.value f.castSucc (singletonTest v))]
| .featureMonotone f a d=>[neg (.value f.castSucc a),pos (.value f.castSucc d)]
| .exactlyLoc p=>(List.finRange (q+1)).map (fun h=>pos (.loc p h))
| .locExclusive p h g=>[neg (.loc p h),neg (.loc p g)]
| .uniqueEarlier v h f a d=>[neg (.loc (Fin.castAdd q v,0) h),neg (.value f.castSucc a),pos (.value f.castSucc d)]
| .uniqueProtectedCrit v h e=>[neg (.loc (Fin.castAdd q v,0) h),neg (.value h (criticalTest e))]
| .uniqueProtectedSingleton v h z=>[neg (.loc (Fin.castAdd q v,0) h),neg (.value h (singletonTest z))]
| .slotOrder z h g=>[neg (.loc (z,0) h),neg (.loc (z,1) g)]
| .featureRowPolarity f j r=>[neg (.row (Fin.natAdd 14 f,j) r),pos (.value f.castSucc (rowTest r))]
| .featureColPolarity f j c=>[neg (.col (Fin.natAdd 14 f,j) c),neg (.value f.castSucc c)]
| .rawDemand v r c k=>
 let rj:Fin 2→Literal q:=fun j=>pos (.row (Fin.castAdd q v,j) r)
 let cj:Fin 2→Literal q:=fun j=>pos (.col (Fin.castAdd q v,j) c)
 if v∈I then (if k.val=0 then [rj 0] else [cj 0])
 else match k.val with | 0=>[rj 0,rj 1] | 1=>[cj 0,cj 1] | 2=>[rj 0,cj 1] | _=>[rj 1,cj 0]
| .blockColPolarity p h c=>[neg (.col p c),neg (.loc p h),neg (.value h c)]
| .blockRowPolarity p h r=>[neg (.rowAt p h r),pos (.value h (rowTest r))]
| .uniqueCellForce v h c=>[neg (.loc (Fin.castAdd q v,0) h),pos (.value h c),pos (.col (Fin.castAdd q v,0) c)]
| .rowUnion h r=>neg (.value h (rowTest r))::(rowAllowed r).map (fun p=>pos (.rowAt p h r))
| .cellCover h r c=>neg (.value h (rowTest r))::pos (.value h c)::((cellRaw q r c)++featurePorts q).map (fun p=>pos (.owns p h r c))
| .cellDisjoint h r c p s=>[neg (.owns p h r c),neg (.owns s h r c)]
| .prefixRaw h r c=>neg (.value h (rowTest r))::pos (.value h c)::
 ((List.finRange (q+1)).filter (fun g=>decide (g≤h))).flatMap (fun g=>
  (cellRaw q r c).map (fun p=>pos (.owns p g r c)))
def schemaClause {q:Nat}(I:Finset F0)(s:Schema q):List (Literal q):=fastCompact I (rawClause I s)
def inc (v:F0)(e:Fin 21):Bool:=decide ((ends e).1=v∨(ends e).2=v)
def criticalNear (v:F0)(e:Fin 21):=(0x3f9e4fe78bf9d2fff47ff11ffae7fe7aff9e4fd6eb6fced6efadb6efbb66df76e79fdaedb7:Nat).testBit (21*v.val+e.val)
theorem criticalNear_ok: ∀(v:F0)(e:Fin 21),criticalNear v e=true ↔ ∃u:F0,aH v u∧testInput (criticalTest e) u=true:=by decide +kernel
def maskIn (a b:Nat):Bool:=(a &&& b)==a
theorem maskMembers (a:Fin 56)(b:Nat) : maskIn (testMask a) b=true ↔ ∀z:F0,testInput a z=true → b.testBit z.val=true := by
 constructor
 ·intro h z on
  have eq:=congrArg (fun n:Nat=>n.testBit z.val) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,show (testMask a).testBit z.val=true from on] using eq
 ·intro h
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases bit:(testMask a).testBit i with
  | false=>rfl
  | true=>
   have lt:i<14:=by
    by_contra! high
    have bound:testMask a<2^14:=Nat.and_lt_two_pow _ (by decide : 16383<2^14)
    rw [Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) high))] at bit
    contradiction
   exact h ⟨i,lt⟩ bit
def outside (v:F0)(a d:Fin 56):Bool:=maskIn (testMask a) (testMask d ||| (1 <<< v.val))
theorem outside_ok {v:F0}{a d:Fin 56}:outside v a d=true ↔ ∀z:F0,z≠v→testInput a z=true→testInput d z=true:=by
 rw [outside,maskMembers]
 constructor
 ·intro h z ne on
  have nz:v.val≠z.val:=fun e=>ne (Fin.ext e.symm)
  simpa [testInput,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,nz] using h z on
 ·intro h z on
  by_cases eq:z=v
  ·simp [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,eq]
  ·simp [Nat.testBit_or,show (testMask d).testBit z.val=true from h z eq on]
def schemaOK {q:Nat} (I:Finset F0) : Schema q→ Bool
| .truth=>true | .andIntro a | .andLeft a | .andRight a=>asAnd a
| .featureIneligible _ v=>decide (v∈I)
| .featureMonotone _ a d=>maskIn (testMask a) (testMask d)
| .exactlyLoc p=>portOK I p | .locExclusive _ h g=>decide (h≠g)
| .uniqueEarlier v h f a d=>decide (v∈I ∧ f.val<h.val) && outside v a d
| .uniqueProtectedCrit v _ e=>decide (v∈I) && criticalNear v e
| .uniqueProtectedSingleton v _ _=>decide (v∈I)
| .slotOrder _ h g=>decide (g<h)
| .rawDemand v r c _=>decide (35≤(rowTest r).val ∧ c.val<35) && outside v (rowTest r) c
| .uniqueCellForce ..=>false
| .cellDisjoint _ _ _ p s=>decide (p≠s)
| _=>true
end Fano.Holes.Slots
end
section
namespace Fano.Holes.Slots
open Finset
def atHost {q:Nat}(I:Finset F0)(U:Tables q)(p:Port q)(h:Fin (q+1)):Bool:=
 portOK I p && decide (U.host p=h)
def eval {q:Nat}(I:Finset F0)(U:Tables q):Atom q→Bool
| .truth=>true | .value h c=>U.value h c | .loc p h=>atHost I U p h
| .row p r=>U.row p r | .col p c=>U.col p c
| .rowAt p h r=>U.row p r && atHost I U p h
| .owns p h r c=> (U.row p r && atHost I U p h) && U.col p c
def evalLit {q:Nat}(w:Atom q→Bool)(l:Literal q):Bool:=w l.2==l.1
def Sat {q:Nat}(w:Atom q→Bool)(ls:List (Literal q)):Prop:=∃l∈ls,evalLit w l=true
@[simp] theorem eval_pos {q}(w:Atom q→Bool)(a:Atom q):evalLit w (pos a)=w a:=by simp [evalLit,pos]
@[simp] theorem eval_neg {q}(w:Atom q→Bool)(a:Atom q):evalLit w (neg a)= !w a:=by simp [evalLit,neg]
@[simp] theorem eval_const {q} (I:Finset F0) (U:Tables q) (b:Bool) : evalLit (eval I U) (constL b)=b:=by simp [evalLit,eval,constL]
@[simp] theorem cons_sat {q}(w:Atom q→Bool)(l:Literal q)(s:List (Literal q)):
  Sat w (l::s)↔evalLit w l=true∨Sat w s:=by simp [Sat]
@[simp] theorem nil_sat {q}(w:Atom q→Bool): ¬ Sat w []:=by simp [Sat]
theorem port_ok_live {q E:Nat}{I:Finset F0}{U:Tables q}(V:Valid I E U)(p:Port q)
  (on:U.live p=true):portOK I p=true:=by
 obtain ⟨z,j⟩:=p
 induction z using Fin.addCases with
 | left v=>
  by_cases iv:v∈I
  ·fin_cases j
   ·simp [portOK,inel]
   ·change U.live (Fin.castAdd q v,1)=true at on
    rw [V.onePort v iv] at on;contradiction
  ·simp [portOK,inel,iv]
 | right f=>simp [portOK,inel]
theorem loc_allowed {q E}{I:Finset F0}{T:Tables q}(V:Valid I E T)(p:Port q):
  hostOK p.1 ((ordered T).host p)=true:=by
 obtain ⟨z,j⟩:=p
 induction z using Fin.addCases with
 | left v=>simp [hostOK]
 | right f=>simpa [hostOK] using feature_location_allowed V f j
theorem only_one {q}(z:Fin (14+q))(h:Fin (q+1))(u:onlyRoot z=true)(a:hostOK z h=true):
  h=Fin.last q:=by
 apply Fin.ext
 induction z using Fin.addCases with
 | left v=>simp [onlyRoot] at u;have:=h.isLt;simp [u] at *;omega
 | right f=>simp [onlyRoot] at u;simp [hostOK] at a;have:=h.isLt;change h.val=q;omega
theorem nloc_ok {q E} {I:Finset F0} {T:Tables q} (V:Valid I E T) (p:Port q) (h:Fin (q+1)) :
  evalLit (eval I (ordered T)) (nloc I p h)=atHost I (ordered T) p h := by
 have allowed:=loc_allowed V p
 by_cases good:portOK I p=true
 ·by_cases ha:hostOK p.1 h=true
  ·by_cases u:onlyRoot p.1=true
   ·have eq: (ordered T).host p=h :=(only_one _ _ u allowed).trans (only_one _ _ u ha).symm
    simp [nloc,atHost,ha,good,u,eq]
   ·simp [nloc,atHost,ha,good,u,eval]
  ·have ne:(ordered T).host p≠h:=by rintro rfl;exact ha allowed
   simp [nloc,atHost,ha,good,ne]
 ·simp [nloc,atHost,good]
theorem nval_ok {q E} {I:Finset F0} {U:Tables q} (V:Valid I E U) (h:Fin (q+1)) (c:Fin 56) :
  evalLit (eval I U) (nval h c)=U.value h c := by
 by_cases last:h.val=q
 ·have e:h=Fin.last q:=Fin.ext last
  simp [nval,last,e,V.output]
 ·simp [nval,last,eval]
theorem unique_row {q E}{I:Finset F0}{U:Tables q}(V:Valid I E U)(v:F0)(iv:v∈I)
  (r:Fin 35)(support:testInput (rowTest r) v=true):
  U.row (Fin.castAdd q v,0) r=decide (r.val<21):=by
 by_cases lt:r.val<21
 ·let e:Fin 21:=⟨r.val,lt⟩
  have eq:r=flagRow e:=Fin.ext rfl
  rw [eq,row_flag,test_flag] at support
  have ep:(ends e).1=v∨(ends e).2=v:=by
   simp only [aL,Bool.or_eq_true,decide_eq_true_eq] at support
   exact support.imp Eq.symm Eq.symm
  rw [decide_eq_true lt,eq]
  exact (V.located v iv).2.1 e ep
 ·simp [lt]
  let z:F0:=⟨r.val-21,by have:=r.isLt;omega⟩
  have eq:rowTest r=singletonTest z:=by apply Fin.ext;simp [rowTest,lt,singletonTest,z];omega
  cases on:U.row (Fin.castAdd q v,0) r
  ·rfl
  ·have yes:=(V.rowSound _ _ on).2.1
   rw [eq,(V.located v iv).2.2.2.2 z] at yes;contradiction
theorem nrow_ok {q E} {I:Finset F0} {U:Tables q} (V:Valid I E U) (p:Port q) (r:Fin 35) :
  evalLit (eval I U) (nrow I p r)=U.row p r := by
 obtain ⟨z,j⟩:=p
 induction z using Fin.addCases with
 | right f=>simp [nrow,portOK,inel,rawOn,eval]
 | left v=>
  by_cases s:testInput (rowTest r) v=true
  ·by_cases iv:v∈I
   ·fin_cases j
    ·simpa [nrow,portOK,inel,rawOn,iv,s] using (unique_row V v iv r s).symm
    ·have off:=V.onePort v iv
     cases e:U.row (Fin.castAdd q v,1) r
     ·simp [nrow,portOK,inel,rawOn,iv,e]
     ·have on:=(V.rowSound _ _ e).1;rw [off] at on;contradiction
   ·simp [nrow,portOK,inel,rawOn,iv,s,eval]
  ·have off:U.row (Fin.castAdd q v,j) r=false:=by
    cases e:U.row (Fin.castAdd q v,j) r
    ·rfl
    ·exact (s (by simpa [Tables.literal] using (V.rowSound _ _ e).2.2)).elim
   simp [nrow,rawOn,s,off]
theorem ncol_ok {q E} {I:Finset F0} {U:Tables q} (V:Valid I E U) (p:Port q) (c:Fin 56) :
  evalLit (eval I U) (ncol I p c)=U.col p c := by
 by_cases good:portOK I p=true
 ·by_cases s:rawOn p.1 c false=true
  ·have off:U.col p c=false:=by
    cases e:U.col p c
    ·rfl
    ·have x:=(V.colSound _ _ e).2.2
     obtain ⟨z,j⟩:=p
     induction z using Fin.addCases with
     | right f=>simp [rawOn] at s
     | left v=>simp [rawOn] at s;simp [Tables.literal,s] at x
   simp [ncol,good,s,off]
  ·simp [ncol,good,s,eval]
 ·have off:U.col p c=false:=by
   cases e:U.col p c
   ·rfl
   ·exact (good (port_ok_live V _ (V.colSound _ _ e).1)).elim
  simp [ncol,good,off]
theorem nAnd_ok {q} {I:Finset F0} {U:Tables q} (a b:Literal q) (c:Atom q)
  (eq:eval I U c=(evalLit (eval I U) a && evalLit (eval I U) b)) :
  evalLit (eval I U) (nAnd a b c)=eval I U c := by
 have cn:(constL true:Literal q)≠constL false:=by intro e;have := congrArg Prod.fst e;contradiction
 by_cases af:a=constL false
 ·simp [nAnd,af,eq]
 by_cases bf:b=constL false
 ·simp [nAnd,bf,eq]
 by_cases at':a=constL true
 ·simp [nAnd,af,bf,at',cn,eq]
 by_cases bt:b=constL true
 ·simp [nAnd,af,bf,at',bt,cn,eq]
 simp [nAnd,af,bf,at',bt]
theorem norm_ok {q E} {I:Finset F0} {T:Tables q} (V:Valid I E T) (a:Atom q) :
  evalLit (eval I (ordered T)) (norm I a)=eval I (ordered T) a := by
 have W:=ordered_valid V
 have rb:∀p h r,evalLit (eval I (ordered T)) (nrb I p h r)=eval I (ordered T) (.rowAt p h r):=by
  intro p h r;apply nAnd_ok;simp [nrow_ok W,nloc_ok V,eval]
 cases a with
 | truth=>rfl | value h c=>exact nval_ok W h c
 | loc p h=>exact nloc_ok V p h | row p r=>exact nrow_ok W p r | col p c=>exact ncol_ok W p c
 | rowAt p h r=>exact rb p h r
 | owns p h r c=>apply nAnd_ok;simp [rb,ncol_ok W,eval]
theorem compact_sound {q E} {I:Finset F0} {T:Tables q} (V:Valid I E T)
  {ls:List (Literal q)} (hit:Sat (eval I (ordered T)) ls) : Sat (eval I (ordered T)) (compact I ls) := by
 obtain ⟨⟨s,a⟩,mem,on⟩:=hit
 have eq:=norm_ok V a
 have ok:evalLit (eval I (ordered T)) (normLit I (s,a))=true:=by
  unfold normLit evalLit at *
  cases s <;> cases e:(norm I a).1 <;> simp_all
 unfold compact
 dsimp only
 split
 ·simp
 ·refine ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩,ok⟩
  by_contra! bad
  have eq':normLit I (s,a)=constL false:=by simpa using bad
  rw [eq',eval_const] at ok;contradiction
end Fano.Holes.Slots
end
section
namespace Fano.Holes.Slots
open Finset
theorem mem_ports {q:Nat}(p:Port q):p∈allPorts q:=by
 obtain ⟨z,j⟩:=p
 exact List.mem_flatMap.mpr ⟨z,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
theorem sat_map {q:Nat}{α:Type}{w:Atom q→Bool}{xs:List α}(f:α→Atom q){x:α}
  (hx:x∈xs)(h:w (f x)=true):Sat w (xs.map (fun i=>pos (f i))):=
 ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,by simpa using h⟩
theorem and_laws {q:Nat}(I:Finset F0)(U:Tables q)(a:Atom q)(ha:asAnd a=true):
  eval I U a=(eval I U (children a).1 && eval I U (children a).2):=by
 cases a <;> simp_all [asAnd,eval,children]
set_option maxHeartbeats 0 in
theorem raw_sound {q E:Nat} {I:Finset F0} {T:Tables q} (V:Valid I E T) (source:q=0 ∨ I.Nonempty)
  (s:Schema q) (ok:schemaOK I s=true) : Sat (eval I (ordered T)) (rawClause I s) := by
 let U:=ordered T
 let w:=eval I U
 have W:Valid I E U:=ordered_valid V
 change Sat w (rawClause I s)
 have posOK:∀p h,atHost I U p h=true ↔ portOK I p=true ∧ U.host p=h:=by simp [atHost]
 have incOK:∀v e,inc v e=true ↔ (ends e).1=v ∨ (ends e).2=v:=by simp [inc]
 cases s with
 | truth=>simp [rawClause,w,eval]
 | andIntro a=>
  have eq:=and_laws I U a ok
  cases e:eval I U (children a).1 <;> cases g:eval I U (children a).2 <;> simp [rawClause,w,eq,e,g]
 | andLeft a=>
  have eq:=and_laws I U a ok
  cases e:eval I U (children a).1 <;> cases g:eval I U (children a).2 <;> simp [rawClause,w,eq,e,g]
 | andRight a=>
  have eq:=and_laws I U a ok
  cases e:eval I U (children a).1 <;> cases g:eval I U (children a).2 <;> simp [rawClause,w,eq,e,g]
 | featureIneligible f v=>
  have iv:v∈I:=of_decide_eq_true ok
  simp [rawClause,w,eval,W.noIneligibleSingleton v iv]
 | featureMonotone f a d=>
  have cond:=((maskMembers a (testMask d)).mp ok : ∀z,testInput a z=true → testInput d z=true)
  cases ha:U.value f.castSucc a
  ·simp [rawClause,w,eval,ha]
  ·simp [rawClause,w,eval,W.monotone f a d cond ha]
 | exactlyLoc p=>
  apply sat_map (fun h=>.loc p h) (List.mem_finRange (U.host p))
  simp [w,eval,atHost,show portOK I p=true from ok]
 | locExclusive p h g=>
  have ne:h≠g:=of_decide_eq_true ok
  simp [rawClause,w,eval,atHost];grind
 | uniqueEarlier v h f a d=>
  obtain ⟨⟨iv,earlier⟩,diff⟩:=(by simpa [schemaOK,outside_ok] using ok :
   (v∈I ∧ f.val<h.val) ∧ ∀z,z≠v→testInput a z=true→testInput d z=true)
  let p:Port q:=(Fin.castAdd q v,0)
  by_cases loc:atHost I U p h=true
  ·have host:U.host p=h:=(posOK _ _).mp loc |>.2
   have before:f.val<(U.host p).val:=host ▸ earlier
   cases act:U.value f.castSucc a
   ·simp [rawClause,w,eval,act]
   ·simp [rawClause,w,eval,(W.located v iv).2.2.2.1 a d diff f before act]
  ·simp [rawClause,w,eval,show atHost I U (Fin.castAdd q v,0) h=false from Bool.eq_false_iff.mpr loc]
 | uniqueProtectedCrit v h e=>
  obtain ⟨iv,n⟩:=(by simpa [schemaOK,criticalNear_ok] using ok : v∈I ∧ ∃u,aH v u ∧ testInput (criticalTest e) u=true)
  let p:Port q:=(Fin.castAdd q v,0)
  by_cases loc:atHost I U p h=true
  ·have col:U.col p (criticalTest e)=true:=(W.located v iv).2.2.1 e n
   have no:=(W.colSound _ _ col).2.1
   rw [((posOK _ _).mp loc).2] at no
   simp [rawClause,w,eval,no]
  ·simp [rawClause,w,eval,show atHost I U (Fin.castAdd q v,0) h=false from Bool.eq_false_iff.mpr loc]
 | uniqueProtectedSingleton v h z=>
  have iv:v∈I:=of_decide_eq_true ok
  by_cases loc:atHost I U (Fin.castAdd q v,0) h=true
  ·have no:=(W.located v iv).2.2.2.2 z
   rw [((posOK _ _).mp loc).2] at no
   simp [rawClause,w,eval,no]
  ·simp [rawClause,w,eval,loc]
 | slotOrder z h g=>
  have lt:g<h:=of_decide_eq_true ok
  have order:U.host (z,0)≤U.host (z,1):=sorted_host T z
  simp [rawClause,w,eval,atHost];grind
 | featureRowPolarity f j r=>
  by_cases act:U.row (Fin.natAdd 14 f,j) r=true
  ·have yes:U.value f.castSucc (rowTest r)=true:=by simpa [Tables.literal] using (W.rowSound _ _ act).2.2
   simp [rawClause,w,eval,yes]
  ·simp [rawClause,w,eval,act]
 | featureColPolarity f j c=>
  by_cases act:U.col (Fin.natAdd 14 f,j) c=true
  ·have no:U.value f.castSucc c=false:=by simpa [Tables.literal] using (W.colSound _ _ act).2.2
   simp [rawClause,w,eval,no]
  ·simp [rawClause,w,eval,act]
 | rawDemand v r c k=>
  obtain ⟨⟨rf,cn⟩,diff⟩:=(by simpa [schemaOK,outside_ok,OneDifference] using ok :
   (35≤(rowTest r).val ∧ c.val<35) ∧ OneDifference v r c)
  obtain ⟨j,rj,cj⟩:=raw_demand W v r c diff rf cn
  by_cases iv:v∈I
  ·have jz:j=0:=by
    by_contra ne
    have je:j=1:=by apply Fin.ext;have:=j.isLt;have:j.val≠0:=fun eq=>ne (Fin.ext eq);change j.val=1;omega
    rw [je] at rj
    have on:=(W.rowSound _ _ rj).1
    rw [W.onePort v iv] at on;contradiction
   subst j;fin_cases k <;> simp [rawClause,w,eval,iv,rj,cj]
  ·fin_cases j <;> fin_cases k <;> simp_all [rawClause,w,eval]
 | blockColPolarity p h c=>
  by_cases loc:atHost I U p h=true
  ·by_cases bit:U.col p c=true
   ·have no:=(W.colSound _ _ bit).2.1
    rw [((posOK _ _).mp loc).2] at no
    simp [rawClause,w,eval,no]
   ·simp [rawClause,w,eval,bit]
  ·simp [rawClause,w,eval,loc]
 | blockRowPolarity p h r=>
  by_cases loc:atHost I U p h=true
  ·by_cases bit:U.row p r=true
   ·have yes:=(W.rowSound _ _ bit).2.1
    rw [((posOK _ _).mp loc).2] at yes
    simp [rawClause,w,eval,yes]
   ·simp [rawClause,w,eval,bit]
  ·simp [rawClause,w,eval,loc]
 | uniqueCellForce _ _ _=>simp [schemaOK] at ok
 | rowUnion h r=>
  by_cases yes:U.value h (rowTest r)=true
  ·obtain ⟨p,host,row⟩:=row_union_of W source h r yes
   apply (cons_sat _ _ _).mpr;right
   apply sat_map (fun p=>.rowAt p h r) (row_mem W row)
   simp [w,eval,atHost,row,host,port_ok_live W _ (W.rowSound _ _ row).1]
  ·simp [rawClause,w,eval,yes]
 | cellCover h r c=>
  by_cases yes:U.value h (rowTest r)=true
  ·cases no:U.value h c
   ·obtain ⟨p,⟨hp,rp,cp⟩,_⟩:=W.coverage h r c yes no
    apply (cons_sat _ _ _).mpr;right;apply (cons_sat _ _ _).mpr;right
    apply sat_map (fun p=>.owns p h r c) (cell_mem W rp cp)
    simp [w,eval,atHost,hp,rp,cp,port_ok_live W _ (W.rowSound _ _ rp).1]
   ·simp [rawClause,w,eval,no]
  ·simp [rawClause,w,eval,yes]
 | cellDisjoint h r c p s=>
  have ne:p≠s:=of_decide_eq_true ok
  simp [rawClause,w,eval,atHost]
  grind [disjoint W]
 | prefixRaw h r c=>
  by_cases yes:U.value h (rowTest r)=true
  ·cases no:U.value h c
   ·obtain ⟨v,j,bound,rp,cp⟩:=initial_raw W r c h yes no
    let p:Port q:=(Fin.castAdd q v,j)
    let g:=U.host p
    apply (cons_sat _ _ _).mpr;right;apply (cons_sat _ _ _).mpr;right
    refine ⟨pos (.owns p g r c),List.mem_flatMap.mpr ⟨g,?_,?_⟩,?_⟩
    ·exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true bound⟩
    ·exact List.mem_map.mpr ⟨p,raw_cell_mem W rp cp,rfl⟩
    ·simp [w,eval,p,g,atHost,rp,cp,port_ok_live W _ (W.rowSound _ _ rp).1]
   ·simp [rawClause,w,eval,no]
  ·simp [rawClause,w,eval,yes]
theorem tableSchema {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T)(source:q=0∨I.Nonempty):
  ∀s:Schema q,schemaOK I s=true → ∃p∈schemaClause I s,eval I (ordered T) p.2=p.1:=by
 intro s ok
 rw [schemaClause,fastCompact_eq]
 obtain ⟨p,mem,hp⟩:=compact_sound V (raw_sound V source s ok)
 exact ⟨p,mem,by simpa [evalLit] using hp⟩
theorem schema_sound_of {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T)(source:q=0∨I.Nonempty):
  ∃w:Atom q→Bool,∀s:Schema q,schemaOK I s=true → ∃p∈schemaClause I s,w p.2=p.1:=⟨_,tableSchema V source⟩
theorem schema_sound_values {q E:Nat}{I:Finset F0}{T:Tables q}(V:Valid I E T)(source:q=0∨I.Nonempty):
  ∃w:Atom q→Bool,(∀h m,w (.value h m)=T.value h m) ∧
   ∀s:Schema q,schemaOK I s=true → ∃p∈schemaClause I s,w p.2=p.1:=⟨_,fun _ _=>rfl,tableSchema V source⟩
end Fano.Holes.Slots
end
section
namespace Packing
def selectMasks {α:Type}(i:Nat):List α→List Nat→List α
 | x::xs,m::ms=>if m.testBit i then x::selectMasks i xs ms else selectMasks i xs ms
 | _,_=>[]
def selectDirections {α β:Type}(introD leftD rightD:α→β):List α→Nat→List β
 | [],_=>[]
 | x::xs,m=>if m=0 then [] else
  let tail:=selectDirections introD leftD rightD xs (m >>> 3)
  let tail:=if m.testBit 2 then rightD x::tail else tail
  let tail:=if m.testBit 1 then leftD x::tail else tail
  if m.testBit 0 then introD x::tail else tail
noncomputable section
inductive Code where
 | leaf (start bits:Nat)
 | fork (lo hi:Code)
def codeOf (tokens : List Nat) : Code :=
 let empty := Code.leaf 0 0
 let stack := tokens.foldr (fun t (st : List Code) =>
  if t=0 then Code.fork (st.headD empty) (st.tail.headD empty) :: st.tail.tail
  else if t%2=1 then Code.leaf (t/2) 0 :: st
  else let k:=t/2-1; Code.leaf ((1 <<< k)-1) k :: st) []
 stack.headD empty
def symbol:Code→Nat→Nat × Nat
 | .leaf start k,w=>(start+(w &&& ((1 <<< k)-1)),w >>> k)
 | .fork lo hi,w=>if w%2=0 then symbol lo (w>>>1) else symbol hi (w>>>1)
def block (tree : Code) (fuel : Nat) (rest : List Nat) : Nat → List Nat :=
 Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
  (fun _ ih w => if w=1 then rest else let p:=symbol tree w; p.1 :: ih p.2) fuel
def decode (tree : List Nat) (words : List Nat) : List Nat :=
 let lookup := codeOf tree
 words.foldr (fun w rest => block lookup 64 rest w) []
def accumulate (xs : List Nat) : Nat → List Nat :=
 List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun x _ ih n => (n+x)::ih (n+x)) xs
def replayData (tags atoms left right : List Nat) : List Nat :=
 let read := List.rec (motive:=fun _ => List Nat → List Nat → List Nat → List Nat)
  (fun _ _ _ => []) (fun t _ next vs ls rs =>
   if t=0 then 0 :: next vs ls rs else
   let k:=t%4
   let a:=vs.headD 0
   let l:=if t.testBit 2 then ls.headD 0 else 0
   let rest:=if t.testBit 2 then ls.tail else ls
   if k=1 then (2*a)::l::next vs.tail rest rs else
   let r:=if t.testBit 3 then rs.headD 0 else 0
   (4*a+1+2*(k-2))::l::r::next vs.tail rest (if t.testBit 3 then rs.tail else rs)) tags
 read atoms left right
end
end Packing
end
section
namespace LRAT

noncomputable section

def neg (l : Nat) : Nat := Nat.xor l 1
def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u:Nat):Nat:=Nat.lor T (Nat.shiftLeft (nat_lit 1) u)
theorem bit_eq_testBit (T l:Nat):bit T l=T.testBit l:=by
 have h:Nat.land (Nat.shiftRight T l) 1=(T >>> l)%2:=Nat.and_one_is_mod _
 unfold bit
 rw [h,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Bool.eq_iff_iff,
  decide_eq_true_eq]
 exact ⟨Nat.eq_of_beq_eq_true,fun h=>h ▸ Nat.beq_refl _⟩
theorem bit_setBit (T u l:Nat):bit (setBit T u) l=(bit T l || decide (u=l)):=by
 have h:setBit T u=T ||| (1 <<< u):=rfl
 rw [h,bit_eq_testBit,bit_eq_testBit,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]

def litVal (a:Nat→Bool)(l:Nat):Bool:=a (l/2) == (l%2 == 0)

def ClauseSat (a:Nat→Bool)(c:List Nat):Prop:=∃ l∈c,litVal a l=true

def FormulaSat (F:List (List Nat)):Prop:=∃ a:Nat→Bool,∀ c∈F,ClauseSat a c
theorem litVal_neg (a:Nat→Bool)(l:Nat):litVal a (neg l) = !litVal a l:=by
 have half:neg l/2=l/2:=by simp [neg,Nat.xor_div_two]
 have low:neg l%2=1 ↔ l%2=0:=by
  change (l ^^^ 1)%2=1 ↔ _
  rw [Nat.xor_mod_two_eq_one]
  omega
 unfold litVal
 rw [half]
 by_cases even:l%2=0
 ·rw [low.mpr even,even];cases a (l/2) <;> rfl
 ·have z:neg l%2=0:=by omega
  have o:l%2=1:=by omega
  rw [z,o];cases a (l/2) <;> rfl
theorem bit_land (x y l:Nat):bit (Nat.land x y) l=(bit x l && bit y l):=by
 rw [bit_eq_testBit,bit_eq_testBit,bit_eq_testBit]
 exact Nat.testBit_and x y l
theorem bit_xor (x y l:Nat):bit (Nat.xor x y) l=(bit x l ^^ bit y l):=by
 rw [bit_eq_testBit,bit_eq_testBit,bit_eq_testBit]
 exact Nat.testBit_xor x y l
theorem bit_zero (l:Nat):bit 0 l=false:=by
 rw [bit_eq_testBit]; exact Nat.zero_testBit l
theorem bit_pow (u l:Nat):bit (Nat.shiftLeft 1 u) l=decide (u=l):=by
 have h:Nat.shiftLeft 1 u=1 <<< u:=rfl
 rw [bit_eq_testBit,h,Nat.one_shiftLeft,Nat.testBit_two_pow]

def mask:List Nat→Nat
 | []=>0
 | l::ls=>setBit (mask ls) l
theorem bit_mask: ∀ (c:List Nat)(l:Nat),bit (mask c) l=true↔l∈c
 | [],l=>by simp [mask,bit_zero]
 | x::xs,l=>by
  rw [mask,bit_setBit,Bool.or_eq_true,bit_mask xs l,decide_eq_true_eq,List.mem_cons]
  exact ⟨fun h=>h.elim Or.inr (fun h=>Or.inl h.symm),
   fun h=>h.elim (fun h=>Or.inr h.symm) Or.inl⟩
section Soundness
variable (a:Nat→Bool)

def MaskSat (m:Nat):Prop:=∃ l,bit m l=true∧litVal a l=true

def BitsFalse (F:Nat):Prop:=∀ l,bit F l=true→litVal a l=false

theorem witness_U {F D:Nat}(hF:BitsFalse a F)(hD:MaskSat a D):
  ∃ w,bit (Nat.xor D (Nat.land D F)) w=true∧litVal a w=true:=by
 obtain ⟨w,hwD,hwv⟩:=hD
 have hwF:bit F w=false:=by
  cases hb:bit F w
  ·rfl
  ·rw [hF w hb] at hwv; exact absurd hwv (by simp)
 exact ⟨w,by rw [bit_xor,bit_land,hwD,hwF]; rfl,hwv⟩
theorem maskSat_of_clauseSat {c:List Nat}(h:ClauseSat a c):MaskSat a (mask c):=by
 obtain ⟨l,hl,hv⟩:=h
 exact ⟨l,(bit_mask c l).mpr hl,hv⟩
end Soundness

end
end LRAT
namespace Replay
open LRAT
noncomputable section
abbrev Record := Nat × List Nat
structure Bucket where
  records : List Record := []
  blocked : Nat := 0
  ready : List Nat := []
def addBinary (v:Nat)(b:Bucket):Bucket:=
  {b with blocked:=setBit b.blocked v,ready:=neg v::b.ready}
inductive Index where
  | nil
  | node (records : Bucket) (l r : Index)
def fetch (t : Index) : Nat → Bucket :=
 Index.rec (motive := fun _ => Nat → Bucket) (fun _ => {})
  (fun rs _ _ il ir k => Bool.rec
   (Bool.rec (ir ((k / 2) - 1)) (il (k / 2)) (Nat.beq (k % 2) 1))
   rs (Nat.beq k 0)) t
def here : Index → Bucket := Index.rec {} (fun rs _ _ _ _ => rs)
def left : Index → Index := Index.rec .nil (fun _ l _ _ _ => l)
def right : Index → Index := Index.rec .nil (fun _ _ r _ _ => r)
def ins (fuel : Nat) (upd : Bucket → Bucket) : Index → Nat → Index :=
 Nat.rec (motive := fun _ => Index → Nat → Index) (fun t _ => t)
  (fun _ ih t k => Bool.rec
   (Bool.rec (.node (here t) (left t) (ih (right t) ((k/2)-1)))
    (.node (here t) (ih (left t) (k/2)) (right t)) (Nat.beq (k%2) 1))
   (.node (upd (here t)) (left t) (right t)) (Nat.beq k 0)) fuel
def insert (item:Record)(t:Index):Index:=
  match item.2 with
  | [x,y]=>ins 32 (addBinary x) (ins 32 (addBinary y) t x) y
  | xs=>List.rec (motive:=fun _=>Index→Index) id
     (fun x _ ih t=>ih (ins 32 (fun b=>{b with records:=item::b.records}) t x)) xs t
def appendUnit (u : Nat) (ls todo : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) todo (fun l _ ih =>
    Bool.rec ih (neg l :: todo) (Nat.beq u (Nat.shiftLeft 1 l))) ls
def examine (f : Nat) (r : Record) (todo : List Nat) : Option (List Nat) :=
  let u := Nat.xor r.1 (Nat.land r.1 f)
  Bool.rec (some (Bool.rec todo (appendUnit u r.2 todo) (Nat.beq (Nat.land u (u-1)) 0)))
    none (Nat.beq u 0)
def allLong (f:Nat)(rs:List Record)(todo:List Nat):Option (List Nat):=
  List.rec (motive:=fun _=>List Nat→Option (List Nat)) some
    (fun r _ ih todo=>Option.rec none ih (examine f r todo)) rs todo
def sweep (_x f:Nat)(b:Bucket)(todo:List Nat):Option (List Nat):=
  Bool.rec none (allLong f b.records (b.ready++todo)) (Nat.beq (Nat.land f b.blocked) 0)
def close (t : Index) (fuel : Nat) : Nat → List Nat → Option Nat :=
 Nat.rec (motive := fun _ => Nat → List Nat → Option Nat) (fun f _ => some f)
  (fun _ ih f todo => List.rec (motive := fun _ => Option Nat) (some f)
   (fun x xs _ => Bool.rec
    (Bool.rec (let ff := setBit f x
          Option.rec none (ih ff) (sweep x ff (fetch t x) xs))
     none (bit f (neg x))) (ih f xs) (bit f x)) todo) fuel
def loadClauses (xs:List (List Nat))(done:Index→List Nat→Bool):Index→List Nat→Bool:=
 List.rec (motive:=fun _=>Index→List Nat→Bool) done (fun c _ next t u=>match c with
  | []=>true
  | l::ls=>next (insert (mask c,c) t) (if ls.all (·==l) then neg l::u else u)) xs

end
end Replay
namespace Replay
open LRAT
variable (a : Nat → Bool)
def Pending (xs : List Nat) := ∀ l ∈ xs, litVal a l = false
def Valid (k:Nat)(b:Bucket):Prop:=
  (∀r∈b.records,MaskSat a r.1) ∧ (litVal a k=false →
    (∀v,bit b.blocked v=true→litVal a v=true) ∧ Pending a b.ready)
def GoodAt : Index→(Nat→Nat)→Prop
  | .nil,_=>True
  | .node b l r,g=>Valid a (g 0) b ∧ GoodAt l (fun n=>g (2*n+1)) ∧ GoodAt r (fun n=>g (2*n+2))
abbrev Good (t:Index):Prop:=GoodAt a t id
theorem emptyValid (k):Valid a k {}:=by simp [Valid,Pending,bit_zero]
theorem parts_good {t g}(h:GoodAt a t g):Valid a (g 0) (here t) ∧
  GoodAt a (left t) (fun n=>g (2*n+1)) ∧ GoodAt a (right t) (fun n=>g (2*n+2)):=by
  cases t with
  | nil=>exact ⟨emptyValid a _,trivial,trivial⟩
  | node b l r=>exact h
theorem fetch_at : ∀{t g},GoodAt a t g→∀k,Valid a (g k) (fetch t k)
  | .nil,_,_,k=>emptyValid a _
  | .node b l r,g,⟨h,hl,hr⟩,k=>by
    change Valid a (g k) (Bool.rec (Bool.rec (fetch r _) (fetch l _) _) b _)
    cases h0:Nat.beq k 0
    ·have nz:=Nat.ne_of_beq_eq_false h0
     cases h1:Nat.beq (k%2) 1
     ·have n:=Nat.ne_of_beq_eq_false h1
      have e:2*(k/2-1)+2=k:=by omega
      simpa only [e] using fetch_at hr (k/2-1)
     ·have n:=Nat.eq_of_beq_eq_true h1
      have e:2*(k/2)+1=k:=by omega
      simpa only [e] using fetch_at hl (k/2)
    ·exact Nat.eq_of_beq_eq_true h0 ▸ h
theorem fetch_good {t}(h:Good a t)(k):Valid a k (fetch t k):=fetch_at a h k
theorem ins_at (upd:Bucket→Bucket):∀fuel t k g,
  (∀b,Valid a (g k) b→Valid a (g k) (upd b))→GoodAt a t g→GoodAt a (ins fuel upd t k) g
  | 0,_,_,_,_,h=>h
  | n+1,t,k,g,hupd,h=>by
    obtain ⟨hb,hl,hr⟩:=parts_good a h
    change GoodAt a (Bool.rec (Bool.rec (.node _ _ (ins n upd _ _)) (.node _ (ins n upd _ _) _) _) (.node _ _ _) _) g
    cases h0:Nat.beq k 0
    ·have nz:=Nat.ne_of_beq_eq_false h0
     cases h1:Nat.beq (k%2) 1
     ·have n1:=Nat.ne_of_beq_eq_false h1
      have e:2*(k/2-1)+2=k:=by omega
      exact ⟨hb,hl,ins_at upd n _ _ (fun j=>g (2*j+2)) (by simpa only [e] using hupd) hr⟩
     ·have n1:=Nat.eq_of_beq_eq_true h1
      have e:2*(k/2)+1=k:=by omega
      exact ⟨hb,ins_at upd n _ _ (fun j=>g (2*j+1)) (by simpa only [e] using hupd) hl,hr⟩
    ·have e:=Nat.eq_of_beq_eq_true h0
     subst k
     exact ⟨hupd _ hb,hl,hr⟩
theorem addBinary_good {k v}(pair:litVal a k=true ∨ litVal a v=true){b}(h:Valid a k b):
    Valid a k (addBinary v b):=by
  refine ⟨h.1,fun off=>?_⟩
  have yes:=pair.resolve_left (by simp [off])
  obtain ⟨maskOK,listOK⟩:=h.2 off
  refine ⟨?_,by simpa [addBinary,Pending,litVal_neg,yes] using listOK⟩
  intro u bitU
  change bit (setBit b.blocked v) u=true at bitU
  rw [bit_setBit,Bool.or_eq_true,decide_eq_true_eq] at bitU
  rcases bitU with old|eq
  ·exact maskOK u old
  ·exact eq ▸ yes
theorem insert_good {item:Record}(hc:MaskSat a item.1 ∧ ClauseSat a item.2){t}(ht:Good a t):
  Good a (insert item t):=by
  unfold insert
  split
  next x y eq=>
    have pair:litVal a x=true ∨ litVal a y=true:=by simpa [ClauseSat,eq] using hc.2
    exact ins_at a _ 32 _ y id (fun _ h=>addBinary_good a pair.symm h)
      (ins_at a _ 32 _ x id (fun _ h=>addBinary_good a pair h) ht)
  next =>
    generalize item.2=zs
    induction zs generalizing t with
    | nil=>exact ht
    | cons x xs ih=>
      apply ih
      apply ins_at a _ 32 t x id _ ht
      intro b h
      exact ⟨by simpa using And.intro hc.1 h.1,h.2⟩

theorem appendUnit_good {u : Nat} (hu : ∃ w, bit u w = true ∧ litVal a w = true)
  (ls todo : List Nat) (ht : Pending a todo) : Pending a (appendUnit u ls todo) := by
 induction ls with
 | nil => exact ht
 | cons l ls ih =>
  change Pending a (Bool.rec (appendUnit u ls todo) (neg l :: todo) _)
  cases he : Nat.beq u (Nat.shiftLeft 1 l)
  ·exact ih
  ·obtain ⟨w,hw,hv⟩ := hu
   rw [Nat.eq_of_beq_eq_true he,bit_pow,decide_eq_true_eq] at hw
   subst w
   simpa [Pending,litVal_neg,hv] using ht
theorem examine_good {f : Nat} {r : Record} {todo} (hf : BitsFalse a f)
  (hr : MaskSat a r.1) (ht : Pending a todo) :
  ∃ q, examine f r todo = some q ∧ Pending a q := by
 have hu := witness_U a hf hr
 dsimp only [examine]
 cases h : Nat.beq (Nat.xor r.1 (Nat.land r.1 f)) 0
 ·cases Nat.beq (Nat.land (Nat.xor r.1 (Nat.land r.1 f)) ((Nat.xor r.1 (Nat.land r.1 f))-1)) 0
  ·exact ⟨_,rfl,ht⟩
  ·exact ⟨_,rfl,appendUnit_good a hu _ _ ht⟩
 ·obtain ⟨w,hw,_⟩ := hu
  rw [Nat.eq_of_beq_eq_true h,bit_zero] at hw
  contradiction
theorem allLong_good {f}(hf:BitsFalse a f):∀{rs todo},(∀r∈rs,MaskSat a r.1)→Pending a todo→
    ∃q,allLong f rs todo=some q ∧ Pending a q
  | [],_,_,h=>⟨_,rfl,h⟩
  | r::rs,td,hr,ht=>by
    obtain ⟨q,hq,hgood⟩:=examine_good a hf (r:=r) (hr r List.mem_cons_self) ht
    change ∃p,Option.rec (motive:=fun _=>Option (List Nat)) none (allLong f rs) (examine f r td)=some p ∧ Pending a p
    rw [hq]
    exact allLong_good hf (fun z hz=>hr z (List.mem_cons_of_mem _ hz)) hgood
theorem sweep_good {x f}(hx:litVal a x=false)(hf:BitsFalse a f){b todo}(vb:Valid a x b)(td:Pending a todo):
  ∃q,sweep x f b todo=some q ∧ Pending a q:=by
  obtain ⟨hb,hr⟩:=vb.2 hx
  have mask0:Nat.land f b.blocked=0:=by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [←bit_eq_testBit,←bit_eq_testBit,bit_land,bit_zero]
    cases h:bit f v <;> cases g:bit b.blocked v <;> try rfl
    exact Bool.noConfusion ((hf v h).symm.trans (hb v g))
  have ok:Pending a (b.ready++todo):=fun l mem=>(List.mem_append.mp mem).elim (hr l) (td l)
  unfold sweep
  rw [mask0]
  exact allLong_good a hf vb.1 ok

theorem close_good {t} (ht : Good a t) : ∀ fuel f todo, BitsFalse a f → Pending a todo →
  ∃ ff, close t fuel f todo = some ff ∧ BitsFalse a ff
 | 0, f, _, hf, _ => ⟨f,rfl,hf⟩
 | _+1, f, [], hf, _ => ⟨f,rfl,hf⟩
 | n+1, f, x::xs, hf, hp => by
  obtain ⟨hx,hxs⟩ : litVal a x = false ∧ Pending a xs := by simpa [Pending] using hp
  change ∃ ff, Bool.rec (motive := fun _ => Option Nat) (Bool.rec (motive := fun _ => Option Nat)
   (Option.rec (motive := fun _ => Option Nat) none (close t n (setBit f x)) (sweep x (setBit f x) (fetch t x) xs))
   none (bit f (neg x))) (close t n f xs) (bit f x) = some ff ∧ BitsFalse a ff
  cases bit f x
  ·cases hn : bit f (neg x)
   ·have hff : BitsFalse a (setBit f x) := by
     intro l hl
     rw [bit_setBit,Bool.or_eq_true,decide_eq_true_eq] at hl
     rcases hl with h|rfl
     ·exact hf l h
     ·exact hx
    obtain ⟨q,hq,hgood⟩ := sweep_good a hx hff (fetch_good a ht x) hxs
    change ∃ ff, Option.rec (motive := fun _ => Option Nat) none (close t n (setBit f x)) (sweep x (setBit f x) (fetch t x) xs) = some ff ∧ BitsFalse a ff
    rw [hq]
    exact close_good ht n _ _ hff hgood
   ·have h := hf _ hn
    rw [litVal_neg,hx] at h
    contradiction
  ·exact close_good ht n _ _ hf hxs
theorem loadClauses_good {done:Index→List Nat→Bool}
 (hd:∀t u,Good a t→Pending a u→done t u=false):∀xs t u,
 (∀c∈xs,ClauseSat a c)→Good a t→Pending a u→loadClauses xs done t u=false
 | [],t,u,_,ht,hu=>hd t u ht hu
 | c::xs,t,u,hs,ht,hu=>by
  have hc:=hs c List.mem_cons_self
  have rest:∀d∈xs,ClauseSat a d:=fun d h=>hs d (List.mem_cons_of_mem _ h)
  have hi:=insert_good a (item:=(mask c,c)) ⟨maskSat_of_clauseSat a hc,hc⟩ ht
  cases c with
  | nil=>simpa [ClauseSat] using hc
  | cons l ls=>
   change loadClauses xs done _ (if ls.all (·==l) then neg l::u else u)=false
   apply loadClauses_good hd xs _ _ rest hi
   split
   ·next same=>
    obtain ⟨x,mem,hx⟩:=hc
    have eq:x=l:=(List.mem_cons.mp mem).elim id (fun h=>beq_iff_eq.mp (List.all_eq_true.mp same x h))
    simpa [Pending,litVal_neg,←eq,hx] using hu
   ·exact hu

end Replay
namespace Replay
open LRAT
noncomputable section
inductive Plan where
  | stop
  | probe (x : Nat) (next : Plan)
  | fork (x : Nat) (left right : Plan)
def optRun (next : Nat → Bool) (o : Option Nat) : Bool := Option.rec true next o
def mergeRun (next : Nat → Bool) (a b : Option Nat) : Bool :=
  Option.rec (optRun next b) (fun f => Option.rec (next f) (fun g => next (Nat.land f g)) b) a
def planRun (t : Index) (p : Plan) : Nat → Bool :=
 Plan.rec (motive := fun _ => Nat → Bool) (fun _ => false)
  (fun x _ ih f => mergeRun ih (close t 10000 f [x]) (close t 10000 f [neg x]))
  (fun x _ _ il ir f => Bool.rec false (optRun ir (close t 10000 f [neg x]))
   (optRun il (close t 10000 f [x]))) p
theorem land_false_left (a : Nat → Bool) {f : Nat} (hf : BitsFalse a f) (g : Nat) : BitsFalse a (Nat.land f g) := by
  intro l hl
  rw [bit_land,Bool.and_eq_true] at hl
  exact hf l hl.1
theorem land_false_right (a : Nat → Bool) (f : Nat) {g : Nat} (hg : BitsFalse a g) : BitsFalse a (Nat.land f g) := by
  intro l hl
  rw [bit_land,Bool.and_eq_true] at hl
  exact hg l hl.2
theorem plan_good (a : Nat → Bool) {t : Index} (ht : Good a t) (p : Plan) :
  ∀ f, BitsFalse a f → planRun t p f = false := by
 induction p with
 | stop => intros; rfl
 | probe x _ ih =>
  intro f hf
  change mergeRun _ (close t 10000 f [x]) (close t 10000 f [neg x]) = false
  cases hx : litVal a x with
  | false =>
   obtain ⟨u,hu,hgood⟩ := close_good a ht 10000 f [x] hf (by simpa [Pending] using hx)
   rw [hu]
   cases close t 10000 f [neg x] with
   | none => exact ih _ hgood
   | some v => exact ih _ (land_false_left a hgood v)
  | true =>
   have hn : Pending a [neg x] := by simp [Pending,litVal_neg,hx]
   obtain ⟨v,hv,hgood⟩ := close_good a ht 10000 f [neg x] hf hn
   rw [hv]
   cases close t 10000 f [x] with
   | none => exact ih _ hgood
   | some u => exact ih _ (land_false_right a u hgood)
 | fork x pl pr il ir =>
  intro f hf
  change Bool.rec (motive := fun _ => Bool) false (optRun _ (close t 10000 f [neg x]))
   (optRun _ (close t 10000 f [x])) = false
  cases hx : litVal a x with
  | false =>
   obtain ⟨u,hu,hgood⟩ := close_good a ht 10000 f [x] hf (by simpa [Pending] using hx)
   rw [hu]
   change Bool.rec (motive := fun _ => Bool) false _ (planRun t pl u) = false
   rw [il _ hgood]
  | true =>
   have hn : Pending a [neg x] := by simp [Pending,litVal_neg,hx]
   obtain ⟨v,hv,hgood⟩ := close_good a ht 10000 f [neg x] hf hn
   rw [hv]
   cases (optRun _ (close t 10000 f [x]))
   ·rfl
   ·exact ir _ hgood
def checkPlan (F:List (List Nat))(p:Plan):Bool:=
 loadClauses F (fun t u=>optRun (planRun t p) (close t 10000 0 u)) .nil []
theorem checkPlan_sound {F p}(h:checkPlan F p=true):¬ FormulaSat F:=by
 rintro ⟨a,ha⟩
 have fail(t u)(ht:Good a t)(hu:Pending a u):optRun (planRun t p) (close t 10000 0 u)=false:=by
  obtain ⟨f,eq,hf⟩:=close_good a ht 10000 0 u (by simp [BitsFalse,bit_zero]) hu
  simpa [optRun,eq] using plan_good a ht p f hf
 exact Bool.noConfusion (h.symm.trans (loadClauses_good a fail F .nil [] ha trivial (by simp [Pending])))

end
end Replay
namespace Replay
open LRAT
noncomputable section
def watchLong (r:Record)(xs:List Nat):Nat→Index→Index:=
 List.rec (fun _ t=>t) (fun x _ ih w t=>ih (w>>>1)
  (if w.testBit 0 then ins 32 (fun b=>{b with records:=r::b.records}) t x else t)) xs
def watchPair (w x y:Nat)(t:Index):Index:=
 let t:=if w.testBit 0 then ins 32 (addBinary y) t x else t
 if w.testBit 1 then ins 32 (addBinary x) t y else t
def watchInsert (c:List Nat)(w:Nat)(t:Index):Index:=
 match c with
 | [x,y]=>watchPair w x y t
 | xs=>watchLong (mask xs,xs) xs w t
def watchLoad (xs:List (List Nat))(done:Index→List Nat→Bool):Nat→Index→List Nat→Bool:=
 List.rec (fun _=>done) (fun c _ next w t u=>match c with
  | []=>true
  | x::ls=>next (w>>>c.length) (watchInsert c w t) (if ls.all (·==x) then neg x::u else u)) xs
theorem watchLong_good (a:Nat→Bool){r:Record}(hr:MaskSat a r.1)(xs:List Nat):
 ∀ w t,Good a t→Good a (watchLong r xs w t):=by
 induction xs with
 | nil=>intros;assumption
 | cons x xs ih=>
  intro w t ht
  apply ih
  split
  ·apply ins_at a _ 32 t x id _ ht
   intro b hb
   exact ⟨by simpa using And.intro hr hb.1,hb.2⟩
  ·exact ht
theorem watchPair_good (a:Nat→Bool){x y:Nat}(pair:litVal a x=true ∨ litVal a y=true)
 (w:Nat){t:Index}(ht:Good a t):Good a (watchPair w x y t):=by
 have e:Good a (if w.testBit 0 then ins 32 (addBinary y) t x else t):=by
  split
  ·exact ins_at a _ 32 _ x id (fun _ h=>addBinary_good a pair h) ht
  ·exact ht
 unfold watchPair
 dsimp only
 split
 ·exact ins_at a _ 32 _ y id (fun _ h=>addBinary_good a pair.symm h) e
 ·exact e
theorem watchInsert_good (a:Nat→Bool){c:List Nat}(hc:ClauseSat a c)(w:Nat){t:Index}
 (ht:Good a t):Good a (watchInsert c w t):=by
 have long (d:List Nat)(s:ClauseSat a d):Good a (watchLong (mask d,d) d w t):=
  watchLong_good a (r:=(mask d,d)) (maskSat_of_clauseSat a s) d w t ht
 cases c with
 | nil=>exact ht
 | cons x xs=>cases xs with
  | nil=>exact long [x] hc
  | cons y ys=>cases ys with
   | nil=>exact watchPair_good a (by simpa [ClauseSat] using hc) w ht
   | cons z zs=>exact long (x::y::z::zs) hc
theorem watchLoad_good (a:Nat→Bool){done:Index→List Nat→Bool}
 (hd:∀t u,Good a t→Pending a u→done t u=false):∀xs w t u,
 (∀c∈xs,ClauseSat a c)→Good a t→Pending a u→watchLoad xs done w t u=false
 | [],_,t,u,_,ht,hu=>hd t u ht hu
 | c::xs,w,t,u,hs,ht,hu=>by
  have hc:=hs c List.mem_cons_self
  have rest:∀d∈xs,ClauseSat a d:=fun d h=>hs d (List.mem_cons_of_mem _ h)
  have hi:=watchInsert_good a hc w ht
  cases c with
  | nil=>simp [ClauseSat] at hc
  | cons l ls=>
   change watchLoad xs done _ _ (if ls.all (·==l) then neg l::u else u)=false
   apply watchLoad_good a hd xs _ _ _ rest hi
   split
   ·next same=>
    obtain ⟨x,mem,hx⟩:=hc
    have eq:x=l:=(List.mem_cons.mp mem).elim id (fun h=>beq_iff_eq.mp (List.all_eq_true.mp same x h))
    simpa [Pending,litVal_neg,←eq,hx] using hu
   ·exact hu
def watchCheck (w:Nat)(F:List (List Nat))(p:Plan):Bool:=
 watchLoad F (fun t u=>optRun (planRun t p) (close t 10000 0 u)) w .nil []
theorem watchCheck_sound {w F p}(h:watchCheck w F p=true):¬FormulaSat F:=by
 rintro ⟨a,ha⟩
 have fail(t u)(ht:Good a t)(hu:Pending a u):optRun (planRun t p) (close t 10000 0 u)=false:=by
  obtain ⟨f,eq,hf⟩:=close_good a ht 10000 0 u (by simp [BitsFalse,bit_zero]) hu
  simpa [optRun,eq] using plan_good a ht p f hf
 exact Bool.noConfusion (h.symm.trans (watchLoad_good a fail F w .nil [] ha trivial (by simp [Pending])))
end
end Replay

namespace LearnedRows
open Replay LRAT
noncomputable section
def rows (xs:List Nat):List (List Nat):=
 let p:=xs.foldr (fun k (t:List Nat×List (List Nat))=>if k==0 then ([],t.1::t.2) else ((k-1)::t.1,t.2)) ([],[])
 p.1::p.2
def addChecked (t:Index)(f:Nat)(c:List Nat)(next:Index→Nat→Bool):Bool:=
 Option.rec (let r:Record:=(mask c,c)
             let tt:=insert r t
             Option.rec true (fun u=>Option.rec true (next tt) (close tt 10000 f u)) (examine f r []))
   (fun _=>false) (close t 10000 f c)
def replay (cs:List (List Nat)):Index→Nat→Bool:=
 List.rec (motive:=fun _=>Index→Nat→Bool) (fun _ _=>false) (fun c _ ih t f=>addChecked t f c ih) cs
def check (F cs:List (List Nat)):Bool:=
 loadClauses F (fun t u=>Option.rec true (replay cs t) (close t 10000 0 u)) .nil []
theorem good (a:Nat→Bool):∀ cs t f,Good a t→BitsFalse a f → replay cs t f=false
 | [],_,_,_,_=>rfl
 | c::cs,t,f,ht,hf=>by
  change addChecked t f c (replay cs)=false
  unfold addChecked
  cases trial:close t 10000 f c with
  | some _=>rfl
  | none=>
   have hc:ClauseSat a c:=by
    apply Classical.byContradiction
    intro bad
    have pending:Pending a c:=by
     intro x mem
     cases hv:litVal a x
     ·rfl
     ·exact (bad ⟨x,mem,hv⟩).elim
    obtain ⟨_,eq,_⟩:=close_good a ht 10000 f c hf pending
    rw [trial] at eq
    contradiction
   have hm:=maskSat_of_clauseSat a hc
   have hi:=insert_good a (item:=(mask c,c)) ⟨hm,hc⟩ ht
   obtain ⟨u,eu,hu⟩:=examine_good a hf (r:=(mask c,c)) (todo:=[]) hm (by simp [Pending])
   dsimp only
   rw [eu]
   obtain ⟨ff,ef,hff⟩:=close_good a hi 10000 f u hf hu
   change Option.rec (motive:=fun _=>Bool) true (replay cs (insert _ t)) (close (insert _ t) 10000 f u)=false
   rw [ef]
   exact good a cs _ ff hi hff
theorem sound {F cs}(h:check F cs=true):¬FormulaSat F:=by
 rintro ⟨a,ha⟩
 have init(t u)(ht:Good a t)(hu:Pending a u):Option.rec (motive:=fun _=>Bool) true (replay cs t) (close t 10000 0 u)=false:=by
  obtain ⟨f,eq,hf⟩:=close_good a ht 10000 0 u (by simp [BitsFalse,bit_zero]) hu
  rw [eq]
  exact good a cs t f ht hf
 exact Bool.noConfusion (h.symm.trans (loadClauses_good a init F .nil [] ha trivial (by simp [Pending])))
end
end LearnedRows
namespace RectangleCompile
open LRAT
noncomputable section
abbrev Literal (α:Type):=Bool × α
inductive Back (α:Type) where
 | nil
 | node (value:Option α)(left right:Back α)
def Back.get {α} (d : Back α) : Nat → Option α :=
 Back.rec (motive := fun _ => Nat → Option α) (fun _ => none)
  (fun a _ _ l r k => Bool.rec (Bool.rec (r (k/2-1)) (l (k/2)) (Nat.beq (k%2) 1)) a (Nat.beq k 0)) d
def Back.head {α}:Back α→Option α:=Back.rec none (fun x _ _ _ _=>x)
def Back.lhs {α}:Back α→Back α:=Back.rec .nil (fun _ l _ _ _=>l)
def Back.rhs {α}:Back α→Back α:=Back.rec .nil (fun _ _ r _ _=>r)
def Back.put {α} (fuel : Nat) (x : α) : Back α → Nat → Back α :=
 Nat.rec (motive := fun _ => Back α → Nat → Back α) (fun t _ => t)
  (fun _ ih t k => Bool.rec (Bool.rec (.node t.head t.lhs (ih t.rhs (k/2-1)))
   (.node t.head (ih t.lhs (k/2)) t.rhs) (Nat.beq (k%2) 1))
   (.node (some x) t.lhs t.rhs) (Nat.beq k 0)) fuel
def makeBack {α}(hash:α→Nat)(F:List (List (Literal α))):Back α:=
 F.foldl (fun d ls=>ls.foldl (fun d p=>d.put 32 p.2 (hash p.2)) d) .nil
def encode {α}(f:α→Option Nat):List (Bool×α)→Option (List Nat)
 | []=>some []
 | p::ps=>do
  let i←f p.2
  let tail←encode f ps
  return (2*(i+1)+if p.1 then 0 else 1)::tail
theorem encode_sat {α}{f:α→Option Nat}{w:α→Bool}{v:Nat→Bool}
  (ok:∀a i,f a=some i→v i=w a):
  ∀{ls:List (Bool×α)}{c},encode f ls=some c→
   (∃p∈ls,w p.2=p.1)→ClauseSat (fun n=>v (n-1)) c:=by
 intro ls
 induction ls with
 | nil=>rintro _ _ ⟨_,h,_⟩;contradiction
 | cons p ps ih =>
  rintro c hit ⟨a,mem,yes⟩
  cases look:f p.2 with
  | none=>simp [encode,look] at hit
  | some i =>
   cases tail:encode f ps with
   | none=>simp [encode,look,tail] at hit
   | some cs =>
    simp [encode,look,tail] at hit
    subst c
    rcases List.mem_cons.mp mem with rfl|rest
    ·refine ⟨_,List.mem_cons_self,?_⟩
     have val:v i=a.1:=(ok _ _ look).trans yes
     rcases a with ⟨b,x⟩;cases b <;> simp_all [litVal,Nat.mul_add,Nat.add_div,Nat.add_mod]
    ·obtain ⟨z,hz,val⟩:=ih tail ⟨a,rest,yes⟩
     exact ⟨z,List.mem_cons_of_mem _ hz,val⟩

def numbered {α}[DecidableEq α](hash:α→Nat)(d:Back α)(a:α):Option Nat:=
 let n:=hash a
 if d.get n=some a then some n else none
def compile {α}[DecidableEq α](hash:α→Nat)(F:List (List (Bool×α))):List (List Nat):=
 F.filterMap (encode (numbered hash (makeBack hash F)))
theorem compile_sat {α} [DecidableEq α](w:α→Bool)(hash:α→Nat)(F:List (List (Bool×α)))
  (h:∀l∈F,∃p∈l,w p.2=p.1):FormulaSat (compile hash F):=by
 let d:=makeBack hash F
 let v:=fun n:Nat=>((d.get n).map w).getD false
 refine ⟨fun n=>v (n-1),?_⟩
 intro c hc
 obtain ⟨l,hl,hit⟩:=List.mem_filterMap.mp hc
 apply encode_sat (f:=numbered hash d) (v:=v) ?_ hit (h l hl)
 intro a i hi
 dsimp only [numbered] at hi
 split at hi
 ·cases hi
  simp_all [v]
 ·contradiction
end
end RectangleCompile
namespace Fano.Holes.Slots
def field (n shift w:Nat):Nat:=(n >>> shift)%(1 <<< w)
def finParam (n k:Nat):Option (Fin n):=
 if h:k<n then some ⟨k,h⟩ else none
def portParam (q k : Nat) : Option (Port q) := do
 return (← finParam (14+q) (k/2), ← finParam 2 (k%2))
def parseSchema (q n : Nat) : Option (Schema q) :=
 let port (i:Nat) := portParam q (field n i 6)
 let host (i:Nat) := finParam (q+1) (field n i 3)
 let row (i:Nat) := finParam 35 (field n i 6)
 let col (i:Nat) := finParam 56 (field n i 6)
 let feature (i:Nat) := finParam q (field n i 3)
 let vertex (i:Nat) := finParam 14 (field n i 4)
 let flag (i:Nat) := finParam 21 (field n i 5)
 let label (i:Nat) := finParam (14+q) (field n i 5)
 let side (i:Nat) := finParam 2 (field n i 1)
 let kind (i:Nat) := finParam 4 (field n i 2)
 match n%32 with
 | 0 => do return .truth
 | 1 => do return .andIntro (.rowAt (← port 5) (← host 11) (← row 14))
 | 2 => do return .andLeft (.rowAt (← port 5) (← host 11) (← row 14))
 | 3 => do return .andRight (.rowAt (← port 5) (← host 11) (← row 14))
 | 4 => do return .andIntro (.owns (← port 5) (← host 11) (← row 14) (← col 20))
 | 5 => do return .andLeft (.owns (← port 5) (← host 11) (← row 14) (← col 20))
 | 6 => do return .andRight (.owns (← port 5) (← host 11) (← row 14) (← col 20))
 | 7 => do return .featureIneligible (← feature 5) (← vertex 8)
 | 8 => do return .featureMonotone (← feature 5) (← col 8) (← col 14)
 | 9 => do return .exactlyLoc (← port 5)
 | 10 => do return .locExclusive (← port 5) (← host 11) (← host 14)
 | 11 => do return .uniqueEarlier (← vertex 5) (← host 9) (← feature 12) (← col 15) (← col 21)
 | 12 => do return .uniqueProtectedCrit (← vertex 5) (← host 9) (← flag 12)
 | 13 => do return .uniqueProtectedSingleton (← vertex 5) (← host 9) (← vertex 12)
 | 14 => do return .slotOrder (← label 5) (← host 10) (← host 13)
 | 15 => do return .featureRowPolarity (← feature 5) (← side 8) (← row 9)
 | 16 => do return .featureColPolarity (← feature 5) (← side 8) (← col 9)
 | 17 => do return .rawDemand (← vertex 5) (← row 9) (← col 15) (← kind 21)
 | 18 => do return .blockColPolarity (← port 5) (← host 11) (← col 14)
 | 19 => do return .blockRowPolarity (← port 5) (← host 11) (← row 14)
 | 20 => do return .uniqueCellForce (← vertex 5) (← host 9) (← col 12)
 | 21 => do return .rowUnion (← host 5) (← row 8)
 | 22 => do return .cellCover (← host 5) (← row 8) (← col 14)
 | 23 => do return .cellDisjoint (← host 5) (← row 8) (← col 14) (← port 20) (← port 26)
 | 24 => do return .prefixRaw (← host 5) (← row 8) (← col 14)
 | _ => none
def portNumber {q}(p:Port q):Nat:=2*p.1.val+p.2.val
def slotAtomKey {q}:Atom q→Nat
 | .truth=>0
 | .value h m=>1+8*(h.val+8*m.val)
 | .loc p h=>2+8*(portNumber p+64*h.val)
 | .row p r=>3+8*(portNumber p+64*r.val)
 | .col p m=>4+8*(portNumber p+64*m.val)
 | .rowAt p h r=>5+8*(portNumber p+64*(h.val+8*r.val))
 | .owns p h r m=>6+8*(portNumber p+64*(h.val+8*(r.val+64*m.val)))
def hashMix (x:Nat):Nat:=
 let x:=((x ^^^ (x >>> 16))*0x45d9f3b)%0x100000000
 let x:=((x ^^^ (x >>> 16))*0x45d9f3b)%0x100000000
 x ^^^ (x >>> 16)
noncomputable def saltTree (xs : List Nat) : RectangleCompile.Back Nat :=
 (xs.foldl (fun (p : Nat × RectangleCompile.Back Nat) x => (p.1+1,p.2.put 32 x p.1)) (0,.nil)).2
noncomputable def slotHash {q}(size buckets:Nat)(salts:RectangleCompile.Back Nat)(a:Atom q):Nat:=
 let x:=slotAtomKey a
 let s:=(salts.get ((hashMix x)%buckets)).getD 0
 hashMix (x+0x9e3779b9*(1+s))%size
def parseTheory {q}(I:Finset F0)(data:List Nat):List (List (Literal q)):=
 data.filterMap (fun x=>do
  let s ← parseSchema q x
  if schemaOK I s then some (schemaClause I s) else none)
theorem parseTheory_sat {q}{I:Finset F0}{v:Atom q→Bool}(data:List Nat)
  (h: ∀ s:Schema q,schemaOK I s=true → ∃ p∈schemaClause I s,v p.2=p.1):
  ∀ ls∈parseTheory I data,∃ p∈ls,v p.2=p.1:=by
 intro ls hl
 obtain ⟨n,_,hn⟩:=List.mem_filterMap.mp hl
 cases hp:parseSchema q n with
 | none=>simp [hp] at hn
 | some s =>
  by_cases hs:schemaOK I s=true
  ·simp [hp,hs] at hn
   subst ls
   exact h s hs
  ·simp [hp,hs] at hn
end Fano.Holes.Slots
namespace Replay
noncomputable section
def readPlans (fuel : Nat) : List Nat → List Plan → Plan :=
 Nat.rec (motive := fun _ => List Nat → List Plan → Plan) (fun _ ps => ps.headD .stop)
  (fun _ ih xs ps => match xs with
   | [] => ps.headD .stop
   | 0 :: rest => ih rest (.stop :: ps)
   | k :: first :: rest =>
    if k%2=0 then ih rest (.probe k (ps.getD first .stop) :: ps)
    else match rest with
     | second :: more => ih more (.fork (k/2) (ps.getD first .stop) (ps.getD second .stop) :: ps)
     | [] => .stop
   | _ => .stop) fuel
end
end Replay
end
section
namespace Fano.Holes.Slots
noncomputable section
def gateAtoms {q}(a:Atom q):List (Atom q):=
 match a with
 | .rowAt .. => [a]
 | .owns p h r _=>[a,.rowAt p h r]
 | _=>[]
def distinctAtoms {q} (xs : List (Atom q)) : List (Atom q) :=
 (xs.foldl (fun (st : RectangleCompile.Back Bool × List (Atom q)) a =>
  let n := slotAtomKey a
  if (st.1.get n).isSome then st else (st.1.put 32 true n,a :: st.2)) (.nil,[])).2
def gateLabels {q}(F:List (List (Literal q))):=
 distinctAtoms (F.flatMap (fun l=>l.flatMap fun p=>gateAtoms p.2))
def definitionSchemas {q}(F:List (List (Literal q))):List (Schema q):=
 (gateLabels F).flatMap (fun a=>[.andIntro a,.andLeft a,.andRight a])
def addDefinitions {q}(I:Finset F0)(F:List (List (Literal q))):List (List (Literal q)):=
 F++((definitionSchemas F).filter (schemaOK I)).map (schemaClause I)
theorem addDefinitions_sat {q}{I:Finset F0}{v:Atom q→Bool}(F:List (List (Literal q)))
  (base: ∀ l∈F,∃ p∈l,v p.2=p.1)
  (schemas: ∀ s:Schema q,schemaOK I s=true → ∃ p∈schemaClause I s,v p.2=p.1):
  ∀ l∈addDefinitions I F,∃ p∈l,v p.2=p.1:=by
 intro l hl
 rcases List.mem_append.mp hl with h | h
 ·exact base _ h
 ·obtain ⟨s,hs,rfl⟩:=List.mem_map.mp h
  exact schemas s (List.mem_filter.mp hs).2
end
end Fano.Holes.Slots
end
section
namespace Fano.Holes.Slots
def requireSupports {q}(vs:List F0)(F:List (List (Literal q))):List (List (Literal q)):=
 F++vs.map (fun v=>(List.finRange q).map (fun f=>pos (.value f.castSucc (singletonTest v))))
theorem requireSupports_sat {q}{v:Atom q→Bool}{vs:List F0}(F:List (List (Literal q)))
  (base: ∀ l∈F,∃ p∈l,v p.2=p.1)
  (extra: ∀ x∈vs,∃ f:Fin q,v (.value f.castSucc (singletonTest x))=true):
  ∀ l∈requireSupports vs F,∃ p∈l,v p.2=p.1:=by
 intro l hl
 rcases List.mem_append.mp hl with h | h
 ·exact base _ h
 ·obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
  obtain ⟨f,hf⟩:=extra x hx
  exact ⟨_,List.mem_map.mpr ⟨f,List.mem_finRange _,rfl⟩,hf⟩
end Fano.Holes.Slots
end
section
namespace Fano.Holes.Slots
noncomputable section
def parseAtomKey (q n : Nat) : Option (Atom q) := do
 match n % 8 with
 | 0 => return .truth
 | 1 => return .value (← finParam (q+1) (field n 3 3)) (← finParam 56 (field n 6 6))
 | 2 => return .loc (← portParam q (field n 3 6)) (← finParam (q+1) (field n 9 3))
 | 3 => return .row (← portParam q (field n 3 6)) (← finParam 35 (field n 9 6))
 | 4 => return .col (← portParam q (field n 3 6)) (← finParam 56 (field n 9 6))
 | 5 => return .rowAt (← portParam q (field n 3 6)) (← finParam (q+1) (field n 9 3)) (← finParam 35 (field n 12 6))
 | 6 => return .owns (← portParam q (field n 3 6)) (← finParam (q+1) (field n 9 3)) (← finParam 35 (field n 12 6)) (← finParam 56 (field n 18 6))
 | _ => none
end
end Fano.Holes.Slots
end
section
namespace Fano.Holes.Slots
def PathSat {q}(w:Atom q→Bool)(u:List (Literal q)):Prop:=∀p∈u,w p.2=p.1
end Fano.Holes.Slots
end
section
namespace CompactForward
open RectangleCompile LRAT
noncomputable section

theorem choose {α}(a b:Nat)(x y:α):Bool.rec x y (Nat.beq a b)=(if a=b then y else x):=by
 cases e:Nat.beq a b
 ·have h:a≠b:=fun eq=>by subst b;simp at e
  simp [h]
 ·simp [Nat.eq_of_beq_eq_true e]
theorem focus (t:Back α)(k:Nat):t.get k=if k=0 then t.head else
  if k%2=1 then t.lhs.get (k/2) else t.rhs.get (k/2-1):=by
 cases t <;> simp only [Back.get,Back.head,Back.lhs,Back.rhs,choose] <;> split_ifs <;> rfl
theorem successor (t:Back α)(x:α)(f k:Nat):t.put (f+1) x k=
  if k=0 then .node (some x) t.lhs t.rhs else
  if k%2=1 then .node t.head (t.lhs.put f x (k/2)) t.rhs else
  .node t.head t.lhs (t.rhs.put f x (k/2-1)):=by
 simp only [Back.put,choose]
theorem get_put_origin {α}(f:Nat)(x:α)(t:Back α)(k j:Nat)(y:α)
   (hit:(t.put f x k).get j=some y):(j=k∧x=y)∨t.get j=some y:=by
 induction f generalizing t k j with
 | zero=>exact .inr hit
 | succ f ih =>
   rw [focus,successor] at hit
   rw [focus]
   by_cases kz:k=0 <;> by_cases ko:k%2=1 <;> by_cases jz:j=0 <;> by_cases jo:j%2=1 <;>
     simp only [ite_eq_left,ite_eq_right,kz,ko,jz,jo,Back.lhs,Back.rhs,Back.head] at hit ⊢
   all_goals first
     | exact .inr hit
     | exact .inl ⟨by first | omega | trivial,Option.some.inj hit⟩
     | (rcases ih _ _ _ hit with ⟨eq,h⟩|h
        · exact .inl ⟨by omega,h⟩
        · exact .inr h)

structure Map where
 next:Nat
 fwd:Back Nat

def put (d:Map)(key:Nat):Map:=
 if (d.fwd.get key).isSome then d else ⟨d.next+1,d.fwd.put 32 d.next key⟩

def Good {α}(key:α→Nat)(w:α→Bool)(d:Map):Prop:=
 ∃v:Nat→Bool,∀a i,d.fwd.get (key a)=some i→i<d.next∧v i=w a

theorem good_put {α}{key:α→Nat}{w:α→Bool}{d:Map}(inj:Function.Injective key)
  (good:Good key w d)(a:α):Good key w (put d (key a)):=by
 unfold put
 split
 ·exact good
 ·obtain ⟨v,hv⟩:=good
  refine ⟨fun i=>if i=d.next then w a else v i,?_⟩
  intro b i hit
  rcases get_put_origin 32 d.next d.fwd (key a) (key b) i hit with ⟨eq,rfl⟩|prior
  ·obtain rfl:=inj eq
   exact ⟨Nat.lt_succ_self _,ite_eq_left rfl⟩
  ·obtain ⟨lt,eq⟩:=hv _ _ prior
   exact ⟨Nat.lt_succ_of_lt lt,(ite_eq_right (Nat.ne_of_lt lt)).trans eq⟩

open Fano.Holes.Slots
def seeds {q}(a:Atom q):List (Atom q):=
 match a with
 | .rowAt p h r=>[a,.row p r,.loc p h]
 | .owns p h r c=>[a,.rowAt p h r,.row p r,.loc p h,.col p c]
 | _=>[a]
def table {q}(xs:List (List (Bool×Atom q))):Map:=
 xs.foldl (fun d ls=>ls.foldl (fun d p=>(seeds p.2).foldl (fun d a=>put d (slotAtomKey a)) d) d)
  (put ⟨0,.nil⟩ (slotAtomKey (.truth:Atom q)))
theorem good_table {q}(w:Atom q→Bool)(inj:Function.Injective (@slotAtomKey q))
  (xs:List (List (Bool×Atom q))):Good slotAtomKey w (table xs):=by
 unfold table
 apply List.foldlRecOn (motive:=Good slotAtomKey w)
 ·apply good_put inj
  exact ⟨fun _=>false,fun _ _ hit=>by contradiction⟩
 ·intro d h ls _
  apply List.foldlRecOn (motive:=Good slotAtomKey w) ls _ h
  intro e ge p _
  exact (seeds p.2).foldlRecOn _ ge (fun _ g a _=>good_put inj g a)
theorem digits {b a c h k:Nat}(ha:a<b)(hc:c<b):
  (a+b*h=c+b*k) ↔ a=c ∧ h=k:=by
 constructor
 ·intro eq
  have rem:=congrArg (fun n=>n%b) eq
  change (a+b*h)%b=(c+b*k)%b at rem
  simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at rem
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0<b) (Nat.add_left_cancel eq)⟩
 ·rintro ⟨rfl,rfl⟩;rfl

theorem port_inj {q}{p t:Fano.Holes.Port q}(h:portNumber p=portNumber t):p=t:=by
 unfold portNumber at h
 rw [Nat.add_comm (2*_),Nat.add_comm (2*_)] at h
 obtain ⟨a,b⟩:=(digits p.2.isLt t.2.isLt).mp h
 exact Prod.ext (Fin.ext b) (Fin.ext a)

theorem inject_key {q:Nat}(bound:q≤7):Function.Injective (@slotAtomKey q):=by
 intro a b same
 cases a <;> cases b <;> simp only [slotAtomKey] at same
 all_goals try first | rfl | omega
 all_goals
  simp (disch:=first | (unfold portNumber;omega) | omega) only [Nat.add_left_cancel_iff,
   Nat.mul_right_inj (by decide:8≠0),digits] at same
  obtain ⟨a,b⟩:=same
  repeat' obtain ⟨_,b⟩:=b
  congr 1 <;> first | (apply Fin.ext;assumption) | (apply port_inj;assumption)

end
end CompactForward
namespace Fano.Holes.Slots
open Fano.Holes.Slots LRAT CompactForward
noncomputable section
def internFormula {q}(xs ys:List (List (Literal q))):List (List Nat):=
 if q≤7 then ys.filterMap (RectangleCompile.encode (fun a=>(CompactForward.table xs).fwd.get (slotAtomKey a))) else []
theorem internFormula_sat {q}(w:Atom q→Bool)(xs ys:List (List (Literal q)))
  (sat:∀c∈ys,∃p∈c,w p.2=p.1):FormulaSat (internFormula xs ys):=by
 unfold internFormula
 split
 ·obtain ⟨v,hv⟩:=good_table w (inject_key ‹q≤7›) xs
  refine ⟨fun n=>v (n-1),?_⟩
  intro c hc
  obtain ⟨l,hl,hit⟩:=List.mem_filterMap.mp hc
  exact RectangleCompile.encode_sat (fun a i h=>(hv a i h).2) hit (sat l hl)
 ·exact ⟨fun _=>false,by simp⟩
end
end Fano.Holes.Slots
end
section
namespace Fano.Holes.Slots
noncomputable section
def exactDefinitions {q}(I:Finset F0)(mask:Nat)(F:List (List (Literal q))):=
 let ds:=if mask=0 then [] else Packing.selectDirections Schema.andIntro Schema.andLeft Schema.andRight (gateLabels F) mask
 F++(ds.filter (schemaOK I)).map (schemaClause I)
theorem exactDefinitions_sat {q}{I:Finset F0}{w:Atom q→Bool}
  (mask:Nat)(F:List (List (Literal q)))(base: ∀c∈F,∃p∈c,w p.2=p.1)
  (law: ∀s:Schema q,schemaOK I s=true → ∃p∈schemaClause I s,w p.2=p.1):
  ∀c∈exactDefinitions I mask F,∃p∈c,w p.2=p.1:=by
 intro c hc
 rcases List.mem_append.mp hc with h|h
 ·exact base _ h
 ·obtain ⟨s,hs,rfl⟩:=List.mem_map.mp h
  exact law s (List.mem_filter.mp hs).2
end
end Fano.Holes.Slots
namespace SchemaCatalog1
def codes : List Nat :=
  Packing.accumulate (Packing.decode [0,0,0,0,0,22,0,0,0,0,1345,185,0,641,73,0,0,539,3713,0,2369,196417,17,0,0,61,14,0,11,4097,0,0,0,0,1153,0,25,23,0,0,67,65537,8193,16,0,18,0,0,0,52,38,49,1025,65,0,0,0,0,0,0,0,44,65473,0,0,191,4161,0,2049,98241,0,31,0,15,42,0,0,0,32769,0,65409,39,13,0,36,0,41,0,137,3009,0,0,0,57,29,0,0,35,3137,0,1281,32641,0,0,0,0,3521,127,37,0,47,53,28,0,0,0,0,0,0,3649,32705,0,98177,0,10,393,69,0,1089,0,21,65345,0,0,193,0,19,0,1473,3457,4033,0,0,0,0,0,9217,0,233,2497,0,0,451,1601,0,2753,48,32,33,0,30,0,0,59,0,257,98113,26,0,0,0,0,0,0,0,196609,0,0,0,50,58,56,55,321,12,0,0,577,833,0,0,449,513,0,961,46,0,0,34,0,0,0,317,3073,0,7169,3265,385,0,0,32577,0,0,2113,2241,51,24,3,0,0,63,0,7,20,0,5,0,0,40,0,45,0,0,98305,319,27,0,129,9] [0x15dee36ab46db55a2f42aab2aab2fb5d77a15d77dd17ccb16baef29b62e8bc89fecee8be658ba2f9962f0997af6baef61,
0x1c17f0b5dc5762eee5b16b97a51febe47fbee8bca6d77daebbe6577dd1790b2ab5b36129a2fb5d77a15d8ba2f29b62d7,
0x3b3a88bd962f658bbc0d7bb7ff89b3d9eedfad75962f6746d77e85f655f7e0f5fb62eee5b177b362eea5f7e0bef,
0x6ea244fef5529fefbc19857de0cc2bef0b436e87ff790fb3deced8b13686db4253fc4ff5f7ff7ddafd17dd9edddb094d1bb61,
0x6cf76f13774415d7e8deced8b5d7edebdaefa9b2c59ef4cf67b8a8a22ec8bbd9b17755786fa36b2fa367b,
0xae728c09b3d9ed2504d9ed75962d75c397a04decaefb5d6577d9ecdd1468b8bffbed65f46d75fb62d7d9d949053fc4921afb2f,
0x36c25293181b17b2c5ba1d5dfa8ecd1d962cf5090e3d89b5e414d16b3d9eedfacf6257b61e280a8b3d9ee052cf6b89b,
0xaeb34575962d7643218a1658bd962d75962dfa1e36b2c5aeb2c5bed658b5dad17a2c39162d86e5b0b4a513d9ecc51798c2e5b0e458,
0x375519ac8b835cf4f67b8397136b89b5cf5171367b3dfe1c742e26d7136bb2ccdbed96a97c4dcb89b37498b,
0x4c769d69d699ecf7a67b3da4a1e9ecf7a67b5c4dbd1508e8142265fd0bda81d22fef55554d5a3d9ec8b,
0x15d7ffaec5cc2e61573099a345f32c5aebaaf7d7b5d77b0eceab96171762e2ec3f4e8a3b3468bf035d7d7b5d761af48c718e,
0x487dc2d4f222b1ed0db6fef92a427fc76843ff89973d455bef49957d94f76fd9ed69ae7ab9ebecdd18b717ffc265ffd7,
0x5fff65ffc4ffadc3790fff45c5fff65ebdb16aafc45ed8b555a8ec3a3b37f13fe97a1f7f12cbb3b62cbfbd5554bef,
0x296919b12bc1bfbd38ca238c185469c668d4a085b6d41d55a93326ca7bd89e97fedb6aed0f76fdf7a32af90f55b5f55bde821ffd8b71,
0x2858b7dcc0f6b7bfb985cc27144719109d0f0d85e65eaab2bd1b61133cd2141d8eacf07637f67b7e80a88cd5151567143cd85907710,
0x3730cc3ac166f0617c9bc185e870b98555cc2e6154bdcc3c310d558f062ba0032e32486e827fe0e37fc2e582cde0c36de0c2f,
0x1a9bd30daa8f685eaac5b88fffb2ffec330afa5a212fe83655ffe25556579286e0643c87c29c5a83fc37bfa3c8790f92d30,
0x50d9556573d55b5f553c5cea065bfa8196fea37f5380018080cb3dc1a032ba063f94dbdb6d11a5b51e1d56cc28f20a5957d9697a25c3,
0x1c2b8986e3ff05ee21aad61a22cf7a2aaa330b625afaac4a1116e585cc2e6132f555e65e88e3fd8b7dc617b886dbc2b984cbd11c7f89447144,
0x6aae6173059bc18fe87061e5385cc0f57b89877307141e85dad2c6fce3bdd875cc2b985730ab9838ffc166f06266f061e5385c,
0x14360bd668a0ce7b4abe7c07995a3ff427fa21eb3395803decf67b5c4dae7ab9eaea2c8cdf7def12f5dc048450b9eae264ccc99332f21f225730,
0x17ae7b3297a15d3a4bb958f7830f7c9bc3fdbde86c0accd1419ef65f7fe7655a45b5d2bd111c6fefe8f7df7be4de1fedef,
0x1794e13ff0eb50ffd3fdb90f655f655c3a657b8b2cf21f3c613fcf7830f7e22f787fb7bf13fe0e3fe8bcace2cabf7f13fced08,
0x34562b3f0067a1cf5fdc765b2c2b9eae7ab9eae7ab94a22e16cc8bdfb35df81ce289595bd6daf21e48b9eae7ab9eae52a8736a5e0c3df25558,
0xddda4ff4ea0ff0e2c190f21f24a5f7def9368958754562b3f774790ffe257b137ec7913f7d8f2228a747befc462d117efcf1,
0x1ff819be0b6d9c3af65b6d1e1d486fbffd0a20ab22b2e1d4da9b29549f7a995ebdf7df88f5efbefc47dfea8ac567e00c,
0x31637c56f56a5a1790e2c0f013e31dc29ed0bf132253443251c205106d7c9b4a64063f33199b3146f197fb2f21f4876daf436e1c57e92981be222e597d,
0x2f1a9f959fbfec3094e1cfb1876c619220ab64beecabecb4bf545b19105113fcac769307780eef183bb0f213da58e03b81370a87efcacfe217fa42fa5882d52,
0xc4847e32b83bd4b32d7b8305d1fdb505902428b5e42910221e89f8030fdbd8dfd28d4b7118b5f85154567f50291edffd1e407441e4711ebdafc4,
0x39cde2c190fb8588367ba7eff4c050150f59c5dc835bf7eff4c051f53b3fed69d3d1e6f849bd90333dba177a2190a00617c083cb4833dfb404a3d462afdaa,
0x121e4459f63eac5669f61ffa2b2f632c100f02a551597b193948bd9ff68b105b463b4c044514de451d97c48767ba1390137f3b4494,
0xbe4da17e26404cb444224392fb64bdf651111401fcda1dedb6a8e5f655f655e8857bd6db3324e3bcf21e43ea565456884251e514583,
0x17b0a6d17d356efc27055828f21fb3a97e851e43c8c06232d7c9b5e4291da2f25fdf5fbebbf652c763b26f6be4da1790a4fc8325f6c97bf55bc86ded,
0x6fd28ecc5ff4ff0a2db0e5f3527dea6e8b998f21e53e3b87421b2e18740945c95f4c856fa1b7c9436f8bc046ded04876be4daf6148dee27de32fa8f1b7edb6d,
0x36145b6852a220dfedefd00d97f5e906db6d0bd562e4220c10ce6b4eb51bb8329529a65493dcab4a4a4c8bd05a32d3e67fa6148ee00a6fc8e23d73d,
0x143950fc9b045b1f0abd3db6da165420c7e026761edb6d0e23c2d2dc3983d5ef52f0ffb582ca93ef53744a297fa1d808b18ec810a14a14a899b067a15,
0x9e4bedb445ca10907993d5ac8ef15f82b2af59a74077b853d67fa881117206d819d86e917fbf7ebdd3f0bfb4f3dc6bbd44690f23d9d32e0d9a2bd84329,
0xdaf936beca211be9e00aa019f8cf04fbd5ca8fd16be4da8d13243c75bd247779137b5f26d9433daf936be3001032db6d9433c97db688bbd4a001b7b6d0a8,
0x23e009d950832d7c9c461e3e96be4daf680150832d7c9436fc283daf9286de58c7f63a3826f6be4daf1f4b5f26d79d40074d378dbf6be4daf1f4,
0x64dad102ab770e6a10afa3c4f6be4a1b53005e95b00a21a748f6db726d2c03c88bc280a21e743daf9286df087a63f6aa1f65bc879ea5bc8,
0x1a2dfa450305d21f5fb1e43e0285da97a44f222e990f8d7fcc63901faf21f7f453c87cfe8f21f6a9fd23b83c0513b2a6144224c436f,
0xccad80436a4d60945b6db7534832db6dbae8a2bc55b05452465b6dad8ca2ae7f9a8a29d4514e790fa7505a0cb6db7d10527ee41e176b181beec514e,
0x1a2a1b60a41339c578cdb18afcd32afb2d45694a1dbca7f9d3e3cff2bd1553032cf753505b298b5f88bdaf715cea2fd378652a29d139,
0x357ded74105a37de69efe68f3fa6f5e6aa3db102a3c8601e95de3cccdea2a7f7a8b68cafd9ccc1eaf67ce6a7d4f82a2b7f78b635e6ac148ddbeff7,
0x1a29bbf9427cc1b2f2ba8779f94079c7879ae1fcf95f99d669b7235ce8b0ace3ef2fe9301e7118bb2b817b045603cffcdc8838eff1b90897f79cdddff48bf35fbce534e7f342b828ec13eb6ff36df9fd81dfcccc975c1717696ff7a2bc3f9,
0x6316e7bd4f767dbaa9f9e3802ee4f13d0ff100e9e03c4f439e313544da03bd8079f3e379f1bcf8de4a7e6080ef1c178b9bc79a739079d4f7c2ef3c2ea1ce130565760a2bfa2ca39215ce661fbda2011effeddf3,
0x4f67b6065dbbdfce099db3d9ecf67b3d883724f717318eef0f325bb5be9a39a3b20f3a3d4e8e26ff367b3d9ecf67b306f67b4801518b73dac00,
0xe94349bb7086a331dbc74dfbe0003b66bf4b315bcd0d4ad2eddf6bbd1a5ac15661a0ddd7aa09fe0d41cd9ecf67b3d9ec81967b9801511d9ef53dea7bbfbfa89b9d9ecf67b,
0x17430a6f3a8a8c081731aa9081ab4867701aa54dea5941768295010254841416a844bb1df68dc368d9ba72902e60a30a028c81604285d28507501dfbcfa6fdccbc0a6fcedef290d6a17425020838014dc7518db23a75cc,
0xd40088996a7bd75fb81dd2840b1848ea801bbcad1c68215659a08d5974de78955fa1150f3b28ab3dd60a5c0a839bbda9ed5a30d56ee7b9563442ed0683ba50ce9a5690cd4ad42ed6702c,
0x1a90e8e02944ea534df1db91d54deddb91ce8cdaefb41c05a0e02d070168380b41c55fe6aa71926a7f8816b15a3842ea5a8256ad41e6130d7167351132,
0xdbfda93be85df6d0b102841e6d3508120f37a05de43cc987ee0c2e981e7506885dc83ce8d69483430d2ce661742521e753505e05d301fbe079b55b4175187eec20f0ee11ab750bad23079d4c582ea5501fa5079b042ef0204ad01c3cda019a96385d4a4edf2250ba9b845d423,
0x1d4e8cf5bf9d0ca3d4e8c7a078c302c82073c71001e78e242076cf75463b5b53dea7b75073531326d07367b3d9ecf67b3d9ee81967bfe1fa7,
0x296b383817a307518db23a75cc7a6e6ede69d4663b79a7787ea5d9a7259d06c695a6a0d212ed00b1373942544e118648eea918648c3247ffff49353deb6b6b336113a397d7393c0043341b70066fa37a3,
0x1b5398596d37576f30b268d1da0d0774a19d3684742e84e02081bf7866d5d2b8147a8c4a6ede8fa512b4cea51b34e6112c2b79e38b75fa902e60a30a028c81604285d28507501dfbcf8de7c52ada8e84,
0x6ab3dd303091caf3f06673989916a08205d4b4602aa661665090d595682b80111b2ab0209a09db57420f302eabb9a3a41051d20828e9041473ca7dead4f7326165a9cc2c,
0x341a9f0b3683cc23b02ece1e6c1a36ca1778101820f1507ed66c10ba6879b42a76104742e842041504040c1eb41c7307d892aa23b53dcc00b3d9ecf640cb3dd40088987bd4f7bc1f6,
0x17005d3cdceaa6261edfb073b2d4efe039d9b2c59b0b980ee4003bc712d13b34b1a10636692f0f297e379189a4e785879ca7650bac1f005df220f3cf05da9f2a6c696ea174b360b1a803f5be17421020f120f3b685d,
0x367b3d9ecc74b601a8a88dae004469ef53ddc7b9b4ccb3d9ecf67b3d9ecf67b3dea74f01e1e1c7890fd082243a780f13d0e78c,
0xf548e2aff367b3d9ecf67be065cd002a71d9ede004e3b3dea7bb3bfb0a39c569d6fe38269b67b3d9ecf67b4b0e819bc64dfd40dcecf67,
0x10896b3230167b3d9ee8c77ab1ed04e3a695a4dbb9ec55063773dbb6ae9664602cf67b3d9ecf7470d774ad350690978e3ce6dc19b04a862461923baa477548e,
0xe9b423a17421020a8256ab07ad07162abbe721e6112b842ea5a8256ad41e6122217420f302d802ef56a5d07ed66d10bb41b1844a19d3684742e844b02c089421ae0bb414a05021fa112e2b79e2dd7ea40225816044a19a405d,
0x37929f929f9cc3f68ef40cdc163b26939e54d07794eca17583bc3f5e2177c883ce687eb442ed4f95346d41e70b0ba59b058d401fa119a17421020f1407eb4847885da0d4f9d879847605d9c3cd83634b650bbc080c1078a83f6b36085d504159b42a7c,
0xc476b6b6a7b310731255470e84eb4ec42eb8d38dd1fc9e6310e91dd523baa477548eeaa43c87ee9c05d380b41c05a0e46b537278a9c002ee4f0e390c6f2f0f3,
0x4f7a9effa14d60ef98866de4a7e7c52fc52cb42ecd2c081a581034b78794a584d4e249058dbb858e470212793cc978066835708498341aa9f9e4f0673f6b6b1f6093810f27bd6d6e6602767b3d9ee,
0x6b3d9e23bb53dd40088987bd4f6620e6cf67b3d9ecf6c0cbbf627623bdc3cc6387404de0d41cd9ecf67b3c63bb53ddc0088d,
0xcf002e261ef53deee19b6b6b40879b5b5b06fee4f300dcd9ecf67b3d9ecc3bc9002248c3b9ed600462ded4ecdce5b88498372793d43a97da17420e3500ff06a0e6,
0x183fa19cb5b5b53e70b9e0d89b9c804867293261f7e38b93735bbcec789989da3d4e8d0407662275c6bef7cfc49538ee4a0b1e38231b67c0202c429189d9ecf67b3d9edc73400b3d9ecf6e3,
0x9ee81977c63d44c935bd9fc9e01879bc70e3dbb93cb885dc9e49689b82cff0727f8807b5f9341b93ccf4f36d6d6d6310f31ecf67a8992382ef0d8f84fc7b3d9ecf6e3,
0x13dafc9a0d0bc727c198b9a3cc3ce8c0407789889d71b46603f6b6b3b6093e07d889b55507eb077f081378e0cc5cd1f07f9b3dd518ed6d6d6430f36b6b6b17839b3d9ecf67b,
0x2e32f3347d278ec6b56ddc83f351e316f0da858dadadadacfa284fdada9ef53dfe5058f03636cfe47890b1711cc8e9d6f9311ba40fc1cdadada9ecec5caf69d6e02424f4d1cd1b30fdc167f839,
0x3553f0fd91c3cda9d4476b6b2b5b7398001622b0e4ed6d6db7b2792e082c41b938b3cdb5b5b0c3cdacc7d08fa43aa468003b6b5b7093b5af914d6a882013e38bcc535c752e3a9,
0x202424d53f3cd30f378e38288127c71c767c13fc71c30419bc70344dce4f94f39c71c21879b5b5b5a043cdadaddbf64e5fb8784ef019c100f3059e68042ed3dab7c27ec163907b079cb5af3b779d96b3f60e766cd1025e1e1a,
0x6d6688127c71c28419bc71c118db3e40a0ce64ce90e7ed6d6f8ce3b5aa1849dadadadd4cdce086473f6b6b1e4058f0e7984fdadadadadb14163c709e76cffa6393b5b5b62dcd,
0x106dc82ec858f396b6b40879b5b53f77423fc7ca058f1c3bdb41e324d6d6f5f827f8e17582c7873a76fc793c802127a0b9cf9d35ee1f10e1a72f8807bd656bdb1e7fe1e1060f34ff100f7f002cf79fd84f9c36d7387279b886688079f37c739f,
0x69d75e08e501c2e8182e95040820340c0a174a8202e82040e1a070182e8208221a0608866ab5d956c818bc10407206008405007ee75e0f0e0090f0827780881e4f01fe21f1e37e0f0e40680de01e37205c08407279bedc101c9900c00203907e0c203ddbc3c20dc9e05708407278a9f9e2a77bf43c2fe4163e645e2126201e7c5daa1e1c9e2a6c1,
0x61181a068ce7e6751fe0937e67557f424eac61b708e08cffc24f3fe09f80412740ce45c10101d80213f7fe19b742a82dbdaa60b07870042c60b41500049dd355fd093a,
0x6a33ab909c2026fdbda9fe049d519d4fe066d5631df847044079ff04fcffc24e922e46210101d3fc13f08d74dc1ae93fe1275467485aaf0a0786,
0x3d0a8025c0f1b55f81e6ab909c20285a9fc0cdaa333fe12755f81e6a9fc0cdaa95f7708e215fdbda9fe049d55bfe13f6f6ae854012e878d,
0x3ff066d40d72a000937f05ab92b07c66fd208d7fc13f5467215fd19d2572d57e079aaa5f8d08e3fe0d6f6a7f8127553fe84fbfe0d6f6a,
0x6fe05daafc0f3554cb0e11c9fc0cdaa37fa63fa1275491a8ffc27eded46ff4c7f424ea923511004fc16ff4336a4ae5400127574d440013f05,
0x35c133a8fe849d57f02eaf63ff09f92305ab826751fd093aaa4888027e0bff06680419b72a000930185d880027e0bff06680419b72a000930185df32a87c7035466fe7f0335fc1606a,
0x1a4332b4930004ff40010cdaa4332b4971004ff4d7fc19b216a11b80027fa6bff0cd42d423f04e0f8ee9a9235d3245fc67572d4df7de11c8d70e1f1c91e9a,
0x181aa43300c33660009fe8549548665692e2009fe9bff0cd90b508dc0013fd300009342d423f04d0f8eba6a06ba648d467572d54df1a11ca81a,
0x1e5ab960b5491a5e35080bf4000b10085de5a8ccaf2bfba6780027e810000b10085de5a84794af4c43213e80424e0700049c80013e80424e050afeded467547f20047063900f1bd0a,
0x3c1780027d0002c4021760446a05c27d00849c0e00093900027cff04995e57e857f6f6a33ab166b4238fedebf3fd0b1ab96abf8176abf03cd57f02ecbff84f95b7afe3fc0b1aa,
0x4a9995d7f427caf2d215332ad460101019be2360004ff40aef5fc6657e0e87844691b5e68239637093a170cd86baf0f1b707a40002c4df7f40f4d502c0004fdc1e90000b137dfd03d35311b84050002c4021760446,
0x63fd0b1ac0009fa3fd0b1b88c420300424ffe849d5cb5785c3c203ae85c1a8ceab5fa008e3fe85895e52bca54cde0309f7fd0b12bca5794a99bb19840400049b7fa13f800162577a233ff43a1e11111a4c75b008e15e5a4,
0x77b76023800280f8c8002c5477680d0300001e13a0807c603d00027c06dc00101c62407c6f0b5011c00001e13a0807c603d00027c067d24078d051807c78c35211c1101d1fe858cf0004f8880e8ff42c6da2e080dff866d7fe16355cb55e160f080e8cd00849a16a8ceac5fb608e00e,
0x800a03e32000b1]) 0
def members : List Nat :=
  Packing.decode [0,0,129,0,0,0,65,0,0,0,197,195,521,33,0,0,0,0,37,897,0,329,137,393,777,0,18,0,0,769,0,97,193,0,0,0,281,113,0,49,133,0,145,385,0,0,265,513,0,0,0,9,0,0,0,409,0,10,6,517,14,0,0,641,0,12,0,0,0,4,20,8,0,131,225,16,0,0,5,17,257] [0x38adc8c5ef0d6db5bc9adbec68009ae7cc0135969de3ba20dbbc76f5fb30279ec55fcdf8373c76ab798e732ed30e6dde3b0026bf062c4f3dbc18bdb1b9e3b3ac01358026b,
0x4dcca5643b1e2f463d89818f6279ad51e9456517ff6eb8acb28bffdbace739ebdffedd7ce73dce74e7dedb77b767ff61ea56ffb7597f0c597dff6ebe362c7dff6eb,
0x26fb7c315539c2d9ec72b6fb05e7cadbed6c555d977765dddd8aabba177761777762ade94e64f43b1edbb0c7b13e6631ec4f91bfdbe18b6ab66,
0x25abc5b7bfadfa1dafeadfa1dafeadfa1dae29ea575fadfbd5bf02f56fc7496a7496a62b159f5ee53a55dce16cf6dbbc3be56df6e660e56df6e46,
0x44cb132e98f8ba74e9d5c09960265eb300f9be2e4cc1f003e022b9ce7aa14eea3e9897b391b7daf1b8ec92a3ca897b,
0xaf1f75cbbcb2ee7b2ef9ce7b2ef2cbb9ee5b32ef9ce46c6337c8b8bc17bb39dc25854a78410b5f2a0bd96684c5d9cf46d2d9f51a552aba4,
0x752604b1cfeeeff67760db6a4c24939cc3d93deaa4deaa669b4f0f64a8bcea3c3d92a3979d47dcf76bcff6bddf6bcf76bcff6bc7efb,
0x217767dd473dd1376d3b87dfdc3eff178fbc3b3215c3efcb87dfec84cef1f78779f77f63b1fd54763c274763d58eeaa3b13a3bb6dc258eec096f,
0x3f76c8cb6df0c54f76f761f7673dfb1fedfb7d8f7ed4ff63fedf639e99d1ecfc6ced7c6d24711d1ec3f1b09576be3638d5db6d07bc8dc239eeb72,
0x1b6db6da711fd89fece23fb13fdd39ce787b39cf4f0f67a459670bb4e9d3a65978ae739e53bfa6e46df6bc6e3b25dd2adeec4deef998,
0x6e1ce77b884ab7c44daec3589de03170cc349bc3bb96719379377a9918e6737f31ec36ef586e557a838702e0c8c6e7ffffd,
0x939557e8a4ab9e2f76db81bc9bc5b3b26c483b77ac24a540c8db8f4294f4f6db6d2e9e2bcfab9f8bb82,
0xc336b9f96dee4abd669e4ab5bb39cc9a1db6dae327b9c6cc9eee46123ae3ac99a4def1f958ea2beb34cd3a74c5e0c876646a7d568ae739e43bfa6e469fbbc6e3b23,
0x9738c39c2e7bbc704738f0f099cf15e030026b39f7b7a99c73f9cf4ce7cb2ca99e99e1d972e5c7d67316ebb3d2b1cb6deefcfa,
0x7e95af71f3363304b5ee88cfe75f7e4ffdb618107e1daa8705bd5509ce73a55d62b7cc56713158c5653d339e9cf5d2bc98ace739,
0x2165824ab4aba84ea26a13a89a66866e86c6692646bb79f7da437fb243019405410def6dacb0b00b8b0ed2af6ecf3b762751,
0x4e7387dd0bb8243b1eb92713b264d0ee95a98972b509b12c5b976bf616e04209770f105961de5fa2de00887c84a8b,
0x269719ccb85dce7be57561f775d756df792edc0ee6e4dee6f7bda27752c12d4f7ec009af018926d24d3d339f7a9d3,
0x4ebc611e123b981fe5c958773a2b5c2e020e579374a1924c5b9c45dd91a8d9ccb9fb6bbb78c256eb11604,
0x111f866926b1374c9a7b51fb1db718edb36ad1a8824bb996003180092ac5e313b4dbb262c4ac6162467732c8d9ccbde18cec06,
0xe82cf4ca89662a37cb2b6e5697cf93e4f9249b4e9349b718c631d189308767dc042,
0xf96cdfbf020046ab66b75ad7b31775ad68b2cf69d44b661d0a7f039400e5dcb317ad6b598bbaa5a,
0x3ad539c3da51132cbbcadb6db595b4556134db35bad68b662ed2d6a90b167dc5a399ed3dc4061f,
0x19733510b71b4d5ffd86f1ed3db6db6da5b6db6db42d2b5cbb190b0c64646464f2dbad6ad,
0x2163b00049413f8feca2edb4b4421ab29446d46cdf7fec5b4286d43bb4548259ed38e455f0,
0xdb6fd34c9db7fb5fb7fffdb4eb699e9d339ce1f74e141415ffff856f776df886ebba75f876c3b8a108452891a91addadd8,
0xdefb83d39d7edcdc787d72cf696f70bb8276d216b7b9661dfa4ddc4c92fa9769ddace059ff1ee2,
0x1bdee3eaaf2f7702edb6db7096a7a739ce7b4e7a5436de02f7b4de436c8002d0d92db780726b7,
0x1b6dbdef7bdeda739cf6d2edbdffef7b96124bb72edbbe09bbb5dc0b06482776f72ed,
0x1c892434caebae2a92817105cb9f65da507acbdef7bdc40af75e0015eebc5cbbeb9ce77b6d,
0x2223b111dd1df9350650aaac425be7df66e5eef85eb16e5ddf755cfbd7bdca55f6b6dd822945289f2e66575d74a3e942dc6e,
0x9f3726e1bc0326a249c39ef739e2b7fb6fb39ce739ce73851f23e47749bdd9eeacf7568e629ab22b1aba2b67b0bffee,
0x48c2f724924f9ce739cf9ff24924eed61242490092424e7f24924ff9,
0x72bee2302bd27bbff0ef7b924872327f4a26e1b9dd717b248c9234abc9ddc919233c55553f649,
0x1bdfc1fdee00c9f70e2cfd355ddac2f7bdef7f3ff9c28282878ff5e0a3fee2f5a4ffc1af7e57f,
0x3ffe7242e783de7026e787c7881fc3707df93bdef7bdffffc3fff8f5c85fcfdee4,
0x214eba70998e9c73932cb2f0fe55760043f2abbcb2c8184fe5499f957bdcffffffff9ce7b4bb6bf,
0x1d66d5d66d68dd6db6e3ffff0ffe7f3fff9c2828dc118ea64ce38231d4118ea1231cc8c705115d38918d3a9046f446,
0x1b7249bafa67d1d7475d1c31d2a52cda3ae187ad1c19b56d987a38f3e59b57e1b5a266d5b66d6a85f59b5759b5a,
0x26e86318ed876a5876d1a76baf18eda76a54eb76d4bb0a96a9fa2e1db58adaada1efb6b432db6db6db6d,
0x392e5cbd3c50ba50bf0fc7916a66516b669662e33984b5ce425473264561233ad918e1c6f3b6db6924d334cd2,
0x92224911f47d12699a64e4bcce77a32c77777676d42dac7b43b43b5b16c16d6098098098e08c7046de327fe7f3f9ce06abdf2,
0x91d5fffe3c3d7bdb6d2161263c6586b40e38c38c5031edb6db6db6d0d708c08d6d046b6db6ffd304609b09b,
0x68bcc3b0496132db6db6db6df2db6db6da5b7bdef7b65da5d876ede49c97bfffffc,
0x138eb4042003c8bcd41e48842c8a465080fdff8a2a4276a76476d77793bb83e13b2fbc81e4,
0x92492460800b6d1169fff69f24924eb5e4fff8c607f927cbbe10,
0x1ffffffff0ffffffffffffffffffffff092492492492492491918c633e3,
0x13ce6266318026b27a18ff2b15f62b0e9955258a492492492493e46318c7a3ad1d6b44fffffff,
0x4b9774baadb4bb715b95b45462b16f8b6d38eff67d4d004d65feb68e7da9e2497a3a004d7ad6b6ef6ec01bd7e7cff39fe,
0x7ffffcebe5859fe5ffa5b7fadb7fa1b124f1ffffffffe4a55924667824bb5fbb6ef76cbbf597bb91aae86a8b,
0x1d1d977a7dad17ad6b2ef5ad556dba3b476b5ad6b5ad6b5ad7fffffffda71c71d77c3e7cf897b9fbfffff,
0x369ee16762b178ad7b805057efd555d9faaed5ccbb6b2ff03c3e7c2f6e1bcebcfe7ec4e1ec2f7e33373e330933e33c33c3b2feb4b7da,
0x36d0b6d0b7ffe952a5e3f19249249192336db6db6db6db6db6db6d,
0x7c6e4cc3e4920424849b40dc045609b75a3adb6db6da71c71c71c48005,
0x492490927d9809685c516c55a7eb40b40bfffb33f5dfd7d608eb51c5b6d2a56ee,
0x36db6db6d0b6d1f1fffffe7f9ffffff55ffcb02492492493d61f249,
0x1a730017800003ef9802088026db6db6db6d21d218e90e95a5690c7aa5ad5d5,
0x10ffffff3af96da52dffa5ad1f24926dfff3f003e7c0005c0000,
0x9f3fe7c927fff93fe49233fadb6db6db6db6db6ddc5b6db6da22d,
0x1d68d2249249249249248f5ad7f8f5ad6a968ffff0ffffffffffffff242323,
0x7d7f6d9378767cf924924fe24009212448ffffffffffffff7d4e6f8ba564960dbad1da3ad1,
0x203ef1040900577c01517980239826ed6f8c7e328b42e8bcfdf829cf29858bffeb6f59c761f8,
0x1b6db6db697b8003be7c050005c03ef80fd53b5ee328dd693004fbf006f77d9bb28,
0x924924923ffffffff18ffc0b6db6db6db6db6db6db6d003716d,
0x24924769f231ff927cff93fe403f005003fffffc919249249249,
0x9249246491918c9249fffffffffffffffffffffff249249249f24f8c9,
0x2318c6318c631ffffffffffffeedc124924924924927c924ff800318c649,
0x1246318c6318c9207f93fc918cfffffffffffff9c8924924924918c6318c63,
0x124f92318c631804900024924006318c6318c924924924923231919,
0x49018c918c918edb6d26db493fe7cf924924924ffffffff9249249,
0x8c62ff3fffffffedb6db6d249249192493ffc09ffffff27fffc3fc9,
0x7fffffffce3adb75ad6b5a26db6d0009249b6db7fedb7fffeda76adff,
0x2020b6db4e3add6b5ad7da71d69c71c71c75b6da0049042b6d2db4a5ff,
0xffffdb6db6f85b6eb431eb5ad7f924924924926db6db6952b74238e38e38e,
0xda12493fffffe49c71dfe493e492203fcff3e3243fc8ffc63fffca0f0,
0x1000b800000842100000000bd96595c7a92d924c359ce64ce356715ce3c1c29d33d,
0x7f650ae65c0eed61c1ef7817b0e6f6f00001905c419657b808e77b801c381c0de4360,
0x40002c012b929331333a4d899c99c99801f26e4ce4ce4cc05ecaf72e07c8e4a93f078dccbd37c3e2f7b805,
0xbad16cc9890952cb0a596580803915c9493aff5349b1331212a007c9b9339339330402572524eb3a4def096e012b929275a2d9931212,
0x88760065c760000792bcb392b249a1d8e965dcada47f96edbedb966a7eb7db7db72cde002572524eb3a4def096ef0012b9292,
0x6da7fcddb76cd2cc7fdbedb6db24981e4af2ce492cc2ed3b96f66966d660024af2cf2cd2ccb6dcb7ab5b36b36500087600bb8ec000,
0x3967249665a5da77adecd2cd2cd4024af2cf2cd2ccb4bb6e5ad5ad9a598043b0cb8ec043b0cb8ecb9ecaf2ce4ac92695e6973d628b,
0x4040780080003eaaaa000faaa207fe2650021d93eaa88bf15000792b,
0x100041e0008000355440035544b6b020002555509555454ec4f2aaf00,
0x1b42d0ed8ec4ec75b16956956b56b4b5e01351212481204d44248000bbd625d964b97648e6b83c,
0x4000000b97172398976592e9ec91cd778796db4edd83eebed2aeadb6d5a55a55ad5a9a1e1b6d,
0xae0040b8000042eb8b9f0000005eeb91cc44f648e6b802f710217648e6b800,
0x10f00f2d000003c00fc002017002017005c42e9eb80020,
0x80084210857b884210857b801e001e5294b2cb000002c501f800,
0x10]
def atCase (i:Nat):List Nat:=Packing.selectMasks i codes members
end SchemaCatalog1
namespace StaticSorted
open LRAT Fano.Holes.Slots
noncomputable section
def atKey (bits width i:Nat):Nat:=(bits >>> (width*i)) &&& ((1<<<width)-1)
def candidate (read:Nat→Nat)(k last fuel:Nat):Nat:=
 Nat.rec (motive:=fun _=>Nat→Nat→Nat) (fun lo _=>lo)
  (fun _ rec lo hi=>let m:=(lo+hi+1)/2
   Bool.rec (rec lo (m-1)) (rec m hi) (Nat.ble (read m) k)) fuel 0 last
def pieceData (headers body fw iw ow sw ww last n:Nat):(Nat→Nat)×(Nat→Nat):=
 let desc:=atKey headers fw
 let field:=fun (x p w:Nat)=>(x>>>p) &&& ((1<<<w)-1)
 let head:=fun s:Nat=>s>>>(ww+sw+ow+iw)
 let first:=fun s=>field s (ww+sw+ow) iw
 let entry:=fun s p:Nat=>
  let w:=field s 0 ww
  let pos:=field s (ww+sw) ow
  let residual:=field body (pos+w*(p-1)) w
  let d:=Nat.rec 0 (fun _ _=>residual) p
  head s+((p+d)<<<(field s ww sw))
 let choose:=fun f (x:Nat)=>candidate (fun j=>f (desc j)) x last (Nat.log2 last+1)
 let read:=fun i:Nat=>let s:=desc (choose first i)
  entry s (i-first s)
 let rank:=fun k:Nat=>let b:=choose head k
  let s:=desc b
  let hi:=(if b=last then n else first (desc (b+1)))-first s-1
  first s+candidate (entry s) k hi (Nat.log2 hi+1)
 (read,rank)
def probe (read rank:Nat→Nat)(k:Nat):Option Nat:=
 let i:=rank k
 if read i=k then some i else none
def formula {q}(read rank:Nat→Nat)(F:List (List (Bool×Atom q))):List (List Nat):=
 F.filterMap (RectangleCompile.encode (fun a=>probe read rank (slotAtomKey a)))
theorem formula_sat {q}(bound:q≤7)(w:Atom q→Bool)(read rank:Nat→Nat)(F:List (List (Bool×Atom q)))
  (good:∀l∈F,∃p∈l,w p.2=p.1):FormulaSat (formula read rank F):=by
 classical
 let v:=fun i=>if ex:∃a:Atom q,slotAtomKey a=read i then w (Classical.choose ex) else false
 refine ⟨fun n=>v (n-1),?_⟩
 intro c hc
 obtain ⟨l,hl,hit⟩:=List.mem_filterMap.mp hc
 apply RectangleCompile.encode_sat (v:=v) ?_ hit (good l hl)
 intro a i found
 dsimp only [probe] at found
 split at found
 next eq =>
  cases found
  have ex:∃b:Atom q,slotAtomKey b=read (rank (slotAtomKey a)):=⟨a,eq.symm⟩
  have same:Classical.choose ex=a:=CompactForward.inject_key bound ((Classical.choose_spec ex).trans eq)
  simp only [v,dite_eq_left ex,same]
 next=>contradiction
def gateSchemas (keys:List Nat)(mask:Nat):List Nat:=
 let gateKey:=fun d k:Nat=>(if k%8=5 then 1 else 4)+d+32*(k/8)
 Packing.selectDirections (gateKey 0) (gateKey 1) (gateKey 2) (keys.filter fun k=>k%8==5 || k%8==6) mask
end
end StaticSorted
namespace SmallSlotCuts
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay
noncomputable section
def keyData:List Nat:=SchemaCatalog1.atCase 6
def keyUsage : List Nat :=
 Packing.decode [0,0,0,0,10,0,29,13,0,41,0,57,0,0,6,8,7,0,9,17,0,33,0,0,0,21,25,3,5] [0x57c19b19e0cd787833c15e0860e1d0346b06416c16319b09209e1e184fdcab1463189e1e08f0f0,
0xb1c18aa3170623d10a4e7df04583820787ba73da7e0854622a258ccf8783ff421c1,
0x2c554b89058aac4622b13b111113a416698c5978319993c9558cc9e0c54,
0x1ea3d3ab6df0f20f762aab972eca9b2a872554aaac82f,
0x72268ecd42e1aaa0d66cb78e45bc3698f698d24b7ec8290c320a43166061d44,
0xafe366936c19609c07a437ffece53c0c36551455549add8c9e5b7d3c8d3,
0x176db6db6fd62731aa1cece1555244ccd66cf5cb20aab9136,
0x2b08911d92d344c83b69ec93b4f2e44cc7a10844d13138e7b321b2c1f5,
0x7a88aa945511dfff3ea8ac8260ac47049edeacd1a1761ab24ba,
0x23cbdcabb7f92534559572bc6ba9863194ecfaaab96155,
0x15372e4b8d35cacf75dd25d2c2e5c9915b7f8f208dab96def7fa,
0x5cbe6eeffb7db1baa5db651b86969052aaea28fe944bc7e6,
0x8c7fcffc7fb75bac6b559659727af1fe8a4364c71a123b2a7d533,
0xe53fdb6db8f8f79d61f47cfdbae8bff94edb7425d0f24b6cb71e,
0x3d7725494acd6ea684bd1390c7b7dbf4aaaa225114c72161e0b826,
0x7a9e0416f53c1ac4e8588f2121697e0cf097281eab9fc15d35d673f77be9afb6d97,
0xf1e11f8d131da46109212339b9dab3c9738fcb9c6b13fd8cf0bbbf7fdabc2c73050c,
0xf9f1c83ddab51200abbe9081e2e57303e1f11527d593f6a29975d174e0a97,
0x1f3fbb5eef17c8082efdddfc7f3cffc4bc577778f8f3cf2eeef5dff3afeeef7f3df,
0xdddeb83c05efcffcfc83df8a60825c57172fe11418f15dae505fe8ccaa958bb35c5c173c,
0x117379e7f76bdde3e2020bf776af1fcf3f8978aeed5c717f17d7cf2eeef5dfbf84bf,
0x7aba7957395555297555499cfe554959b3eaaa2a85c,
0x5888b1c117feedbbf6bdf72aaaaa8ae56d92ac35c97595a73,
0xaab2c11fffb2496222a5595bfdfac4458e09ffffecb111513fdd,
0xcff5555fbf98e6afd4c15961e1ff98e6bffe7a7faaaaffe6342fd,
0x66345a5b2b97fec31bb7db5fdb0c6edb6db29e5667bafe639affafe63,
0x46bf589a07fcfd2ffa57fa5ff577ff8f97ff8da4a52bf98d16a6b6573f,
0x6ed63ac5ac4f618d75fcd1340f6c3972fcbbc31df976b09758571c585d62d636c3,
0xff7efff7fff7ffbfffbf7ffbfe7bffdffeef6c3972eef61cb97eed61758,
0x376ddb7776ab6db76db777777776afbf7efdfffff7ffffdff7ffb,
0x14924aaaaa924a5111454924924aaaa492544511bb6ed,
0x2aaa92492]
def keysAt (i:Nat):=Packing.selectMasks i keyData keyUsage
def plans : List Nat :=
  Packing.decode [0,1,0,0,0,0,0,49,0,0,24,4,69,8,14,20,0,0,0,0,3,6,10,0,12,22,0,16,18] [0x8606f3196ae841eaf12f50e47d1fe8acf376fa5fc30e5b09fffbfff456f43037844b568c1ea462f54565bda3798723e8ff456798035e7e,
0x4c6f0c34350d558ccde5cd336b2bf994f9e6d5f5f96666f53caf2666fb115a966181bc225ab460f52317aa2b0e6fcfffc391f47f97b6466b,
0x2c612b6198daf4c396cc7d3598892aac46d6a61cb646e986775d1d1b15f1f1b150c4ab62e2eeb2322316d66da45be06fa10dae8872de858dd5644396f42775,
0xe370cd481bae612d63b9f58fae61e40de0912d6376d762b2c44d481b84b573e0c4ad8274ebeacd1f807d8dc25a8cdcf9ab3e4534d5f8acb,
0x2a22b52359888ad4b32317ad1a290e6e85d929518f997e2b1fe67c573456b6b06cdf4c8ad5e259be6637a128c895bf15d266ef1e36d2,
0x99be8c256fc565a2b5b5ecc5ea9349837a47c13a8add1dac44256c06f635d3a15968ad31daf095988706e5ea91f04ea2b5b5fd2ba48c0de622f5,
0x2e5c4adb8791f5cd63ae7da5735d6a26a40dc1895b04e86fc43e037836a73f56e6201f78ae6184ad861fe11f0dfa5347e315d6859a903771,
0x95a966c480574206fe316a9f246256d44d4918b543095b5ce5cd9654c8fbc563eb996bc570ff4e7c5f9f10c0dee1eab12b6226a5dbacb096a2b2de9e6,
0x2a231535fd180546df1bcebeb9f126e87ead8dfc5d7c440de6ac7c8db9667ed4d6c64602a599fb535a5396a98de77790feb39e6db38dc66,
0x262e44f6b9f3269ab944a3bdbc1952f486926406abac1b37e96ba4eb6d25588558d65fcc02a06e2244ad8f213ac65a78cd481bbc5e6f306f,
0x4c7a18dd52657a12e198ed8658ec8aec57a4ef53afd5af95bbcfeb076ad7cc9af3d3f285f15ea0b98f55fb2203a44f662c5d55dd5beba3bbf0f7,
0x94fd4da9c2696f42f9fbe14178874c7a37f756fac71afac25c57a3b766af0585683b56be64d79ea17c6feabf3f7b9c1709a5bd0bee282f,
0x432c7645765cf640d1129d0970aadf18538663b61963b22bb15e93ba13855fa14fdf84b4c919d0c4b5fc932337b236e0c8a7c587bc2ab785a4b0b2,
0x5fbcc7a457754b53b1e3221d6f21cd22bbc24af5d58dbe114d8fa0581bf6612c0a17cfdd05cc7ac659ca88abc6662f192d8556c331db,
0xe7212e86e19fbf4921d14f8a70489ec7396eb1f4a6d1d084b0225d13dad7dec9935e7a6e4e7e04fca17c6feabf31eb196e739037172c6,
0x237f227b15ed4d8f425ee637539f9ccaf577e55fab7f35302e1986bbcc5342ff88dd4e7eeadf58e35f5913d84b8af56be63d03ebdfd8c8a7,
0x4b5f3dc3b425cc429c1386f0cc76f690f53ed2d4ec64c4436d862bbf286fc67ef31ebfb4310db4ae03ac2f5d6b8a7eb95af62aaf42ff196bce7eb5f,
0x3f58a6c7d72c258142fa4c898858c4eba10f78ab9961da9312e86e259fbcc7a1b5381643a4663b62c76aef64646588848aed5dec4544216413bf3a10f7807,
0x1632ce74bf577efe351a81bbf788758cabb457bf1ceb50df4229531ef7243ac6457b6df39e8ffc8b5df272ac55aa1cdea01c216c2ab6fca5bc39037e32d1,
0x2d58a67e4b5d0bec7d1af8f7c2c8109759992de8546aeac53c4350de441d6d8c576cbb5a314a98f76921dd08a54c7b9490eabf58c83fe722bd,
0x3f5976a85f31e8ab443e05d38f07d00e9fb9afc170d0de59f0be6ca91fc2fa17cc7ac5d6aac1f9bbab7d603760676e6e4fed5ad2d3d7b54f85e0b5d23ff,
0x8a7d47e7e40eec16ec17ec0c9790c7ea09c4b40b75db192dcf7737c88aedc4da9d6befacbb542f98f455a21f0de81750bc7f6c5a9cc56aa,
0x3e7a0643095b72fb5f5af9935c3c0dd83b48968e884b0264d7370b2c66f525346a86efc83ada729cb25b227b086bab60f82d5af99362b5d2bdd25859,
0xf9eb0bac40cdcee755e02e06e6df67983b4195db35388a8858cd56f19027086beb82fecd7668435fffab1ffb2b599a5aed98b5db5b8e6,
0xb793cf465eb10dbe9aa9f137aaebe3557b8c623cd33f9b7c97f4344fee331e8612c87c4b9379722ae2229d1ae90222e6df51fc6f8329f47e,
0xa27b1114c092fc27e1bf0f72d7c6faaec2f5591709b4444259bfc0b675b7a16f66ff6e44352da98d51fac4096bd77ecda5a7af6c2e05d,
0x12af221efa3496b5f2f221f08ebc70376f3d032b6485425b64b56ae7f73d13db9686f79813996d1710966ff023cd6ceb6f42ded45dbd421aeaee9,
0x8a7bbbf0b8697d77b249d2de55b9bc21a735d2e23f5096b8c45c6dd13e184bf6f05f58274960ded7c3301f827c30d7f77c7faabf27eccdfe,
0x3a25dac276744276d25a66ea2fd55b2be5e215f2d619f3568afe31df459fd4cab95f3c6eaf5368eb9cf4e9a46e473decc5c75cdfe,
0x8cc0947c55c39aa2a4e0ad611ced9183545da9cf6f5e574776ae2b82fec434b1bf55b314bb1d72acdba4b4cdc1ce621d0babcc5c0b0dff9977,
0xb32c5c8921f0cdf337262e73d146887c0f4c37cc5cd923d357a3157918ebce7a95fbad47c696e4cca9b78cd9cfca4b4e7e75d40ff560fe076b,
0x4a3e0ad3f292d0cc15df34e7b057649c6a99e9babee60af3570994541be7646a4b451a19811771d7a3175b7173988432b618355a921f,
0x139ec13d5c27ac2a655caf93171d7393d5e6ff10ef3ea657304f81765f3f2e3f646b2f40fff49168ab432f496bdc9ab67cb09db917ea81,
0x2a6d78f895f9eb0575f2cdf52f77e32d52c0de6ae259d388993b2fd6c82b4311db3ef7c9bfceb9ffacdfaaa25af71f85b435a13d020ad61,
0x11982bbabbe6620a5f58bb539ed4da7988ba9922eb957305ebfc08bb98bb882bc15aae435270ef91bfb4e7b17698b8a7db3731f62ed4e7b,
0x44f4d1a0aed39bbb31f9f949699b8cc0dee20af1776cc5be22e76e7ad4caf94e7b2ac37d9e7c47abe563ec5fb2758a6733d2fac1be62e,
0x1f109db020df28f82b55c9eba3527176af94e7b536ff7f13d77dcdfd9990ccf5babbf7c1be1be9eaf5c8bb54ca73da9b5ab79866eae,
0x22ee4ff67e46e65f23f62ef678d29c1a44bce76ccbe69f53f864dcf3eaffc26f939eb8b9bc8ded8c276ca3e79f05688fd3279f58fa1b437ed7f665af,
0x9bbb5970c15e65fd5cc7de7c15d6cf1aa6f65b3edff65f8cb4cbd320de54e7af65b3edff65f92732d332a65c4f498bd18a6467cfa131abeb,
0x123317947fe93cfae7bf362eafe33e72334db3cfb8d5fcc4fa66bbd7a1689eb52ffacdfea1ec7eface7a9bee9a3effa4f3e65bf2664c5f8df4866,
0x857056ab95ee9cf445c0feeae2edeae9b5c9ab64b5a1bf54dbe5fa9932f39ac384276cccf4dfaa62f4ee1fa37d2377615f0cf866a5e15c89cbf,
0x2c5c5db17f7ced77ff3a69ab86746e62f62d13d60583ece5ac80b56be0df176a73da9b633f8ab91bbb672b9f84fbdf28f999b114c333d6,
0x124e0caad86cdd7305fbf3c973a732e66f00eca4292d7ad613b6f328a9ccc9cc7e2af4606f3a69ab8fbbcbdb3fe56bd9117d2fdf532ae573e,
0xfbfa2b8794d717f89f455a3ae2657309fc4dd75e3efbf036b0b9b4cbaeadffe0ad4570f29ae2ff45689f45fe2642dec8c59c,
0x429ecd0ef8efcc1ecc7ecc2ed6beb9f67395c3f81fc17ea5d07e95924ebab86b40fa0bd39fbcb566f9503698c35d0feebf04eb57c01a,
0x5622df625f767b7584bc8202b6b305a83b45dde5af7f03e82f40acfdffe00d01e82b515c4cb43db45d85bd849c591ca89255a25f42fb,
0xc0fff263a4e72b05a83b5e5af7f03e82f409e7d4ba16d23ebffdabe00d01ea2b82744cb43db45d89f5733a4eb9e7c9c8efc09edb3ef7f,
0x5c416a04d03e82f41daf65e5af1f7df81b41bb2eb1fef897dfbe0ed0235d5982da2a55be5644056c5905a83b45dde5af7f03ea5754ba56e,
0xbf7d84e7e30d4aead5da675ab8ffb2b0ac16a04d05e83b40bd93cfa975abefbf00681b5efe8ae11c275843be96d1272b6175762eb5,
0x113227d0b7b09386395156d3713f6cf99749c807d809dcd704f6c5be54eb68ab4dd6b220b502681f41da04f3ea5d796aafd63eb5f7cff7e06d,
0x6d95cfbdfccba5375a84c0b6c07a06d06e80b9397ff80b413a8ae2644fa16f653167093e1709955bc4fe3ef1f01e82b49cb07413a00d457,
0x3e2a0dd076bd91570ee9bb8935ffe8ae1e535c5fe27d156ae67dc9906e827836d187541da6af6f076dae06dfae3baa5be55fdc0fe75f1d6,
0x2fff04eb67c091945773779701713227d80e55a47b3e1b65497ff7dfbe47e75917bcc9cb1836d83b4ddc9ba39e57ede63bac24e56602b65305a81,
0x210eda5db5dcdd2ffcb86b8dbb96d1532df2b4602b60482d43cf8abefc1ba83e1da4e68de2a65d11eabfd3c9d7dbfbcdf6a5305a83b43ba89fb1025b,
0x259c24e30e556dabf2b65625f276b37e6eb2b91015be2c0ead9f00e8134085b48daf2e09d457e0e4cb797f75970ae85f433aa5e37a01f60276,
0x876b0c47ab787ff7faadf2a05bad6e605b74602b60dd043b06e81f5fbec56903ab67c03a04d02e6ef2ef1f01e82b5ffe09d45713227d0b7b34e,
0x17377ffa2b9ef932f1f076817b2c1d12692b439fff630a701e81f56331f65e8c35ef7f588db82fe4be3958c8782692b4d601f60276460db6,
0x1d5fb24035b3efdf58919126cb3fffa21af6f21ff3b712facbb4b8575b5c2fab9f71e86f6cbeffc63d8b09cdd6af1f3174db7bfb0742da46d,
0x255c35db5c13ad5fbef00d6cfbf7c8c84bad3d85b7e946d61327c4e7483e8f747da1cbc55efea1f2ba3375aa8bc540fa2ee17d23eb9bbffc13a,
0x789597919cb05fb57fefc133f877c9ba25ff6f4ed9a5d3125f2b84056c5df260cb60dd79b4558dd6ba5c16a1bc56a60fb15c135441b6c07a04d7b2,
0x209d78f82b78bc577ff8275e3e00d78e0dde3e14babed5f09507d05f9d7cadcddcedc197a7585c4056cc41b6c09af6455c35d3cbffde3fd1c2b569f7f,
0x10d7bdfd6236e0bf38e07ed6b85d7ab65265b4552bbe568c056c1bab1d89c080f62609b130d7acdfde36e3305a837545aaad9f2322eec2fff,
0x956955b56f95b9781e8374a5767c390bf798539cc35fa2fef916aa98bed5fbe04cfe1df3b757759722515d036c17efee9c1f4c7e36e0bf1ed23d03681f5e3876a97,
0x16f246fb57ff8036438569b687e820b57981d5f7f0fefef3980ed807409a2aefff78f82b515c3ca6b8bfd15a27d17f8990b7b2bd167093ec7,
0x40fe75f06f95d66f03ab67c03a04d02daee6ef2e09d006cf207ac256ea5f2b61656d5bad56b0d7f8b6905f95f453a4ad26680f41bab1,
0x2d9f56503d657b30ba821af39bfbd45aaad9f7bf9196d704e80f41bb25bed413806bdfe8c0f6de3e00d01e8077c7caba5a86eb57c0fac277f09f30d,
0x446bf5e375c9f39abd7a1d483933872f95fada2ab375aa885d5cb0d7e85b4b67cf7fdfe7905a9e6d9f034784440ead9f026811b735726eababb7,
0x290a9b51dd]
theorem reject {q:Nat}{I:Finset F0}(source:q=0 ∨ I.Nonempty)(keys:List Nat)(dir:Nat)
  (ok:¬FormulaSat (internFormula (q:=q) (parseTheory I keys) (exactDefinitions I dir (parseTheory I keys)))){E:Nat}{T:Tables q}(V:Valid I E T):False:=by
 obtain ⟨w,law⟩:=schema_sound_of V source
 apply ok (internFormula_sat w _ _ ?_)
 exact exactDefinitions_sat dir _ (parseTheory_sat keys law) law
theorem rejectStatic {q:Nat}{I:Finset F0}(bound:q≤7)(source:q=0∨I.Nonempty)
  (data:(Nat→Nat)×(Nat→Nat)×List Nat)(p:Plan)(watch:Nat)
  (ok:watchCheck watch (StaticSorted.formula (q:=q) data.1 data.2.1 (parseTheory I data.2.2)) p=true)
  {E:Nat}{T:Tables q}(V:Valid I E T):False:=by
 obtain ⟨w,h⟩:=schema_sound_of V source
 exact watchCheck_sound ok (StaticSorted.formula_sat bound w _ _ _ (parseTheory_sat _ h))
end
end SmallSlotCuts
namespace SchemaQ0Packed
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay SmallSlotCuts
noncomputable section
def S:Finset F0:={}
def rp : List Nat :=
  Packing.decode [0,0,1,0,20,0,0,16,1013,0,0,8,819,0,1035,803,0,18,0,0,0,0,25,1119,0,933,883,12,0,0,0,903,811,0,795,995,0,0,1187,1139,0,1183,0,14,0,6,10] [0x10ff33bae1904366784c421b00a97a59b8cff56c4e5e15873fc3e4a28b1265b601d2ca01d2ca908f0b425aac2342e4ac3bfe2a2c0a4228c77290ae230c772c0a130b,
0x1854cc7884363c04508cff2fb8f0116e005c0f323c0453fcbef5b37e67e90ff17686e74cf09a06e934cee974cf09a06e8547808b99002d24e6400b49,
0x6ed0e9826659f4233aeb289b3db4a7b3dcbca16ad081d0bc233fdee9dcfb2a8b028499c7b70b2f9a2cbdcfb290908fd381556ccc7ba81934cc7ba81,
0x258928513390e2144018ce451102c59621a0e4b073b0c1f219ac2aa785612743e435585550e0aa8a687973a047b82aa29a8262813db39d98dd19c1cda3383,
0x87bf1de1d40a9261c4261c5b0c06cec349d702a27f97847e9dc5e11fa77a59f4ee044dfe3f787936fc3df8efb161520e20e43e324275f9624a,
0x111cbb4d80bf5dbdbb6c7b7be33df176db29a0b5687cd1efa749dcfa749de5182aaceea0470f9fe5e117ef8c5db6c7689d7e749fe5e1100a,
0x530fbdfdde050858b39d8439050b390e7163e7de2b561f3efdde1521f3efb3efc511f3efb0a200c3e7df6d861f3ef1524c152ce761102162da6,
0x14c3e8b047a463d2918f4160f7cd232e83df348cba1b2c11e91854b0691854165823d232683c9bdfe23976382e4a720747b3dcb22b8a12772c8a130b1f3ef,
0x81d80d96074281da303a2d181d0225a36daec47118d91290491091609a2c1342899c8390a200c463644a498992503644253f8990d0983918fc,
0x13d8bb09df34658cb41f8cb93465c7a2efe84675c0c4db6bb]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 0}(V:Valid S E T):False:=
 SmallSlotCuts.reject (Or.inl rfl) (keysAt 0) 0x1041041041041041041041049049049248208208248248249249248241249041041041049048208208241241049249049241249248241249 (LearnedRows.sound (cs:=(LearnedRows.rows rp)) (by decide +kernel)) V
end
end SchemaQ0Packed
namespace SchemaQ1Packed
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay SmallSlotCuts
noncomputable section
def S:Finset F0:={0}
open StaticSorted
def indexed:=pieceData 0x1a3c25af6e42ba32695b5e5c7c63540276b9b81cd4a280cd706fad9d34c99adedf5b022090358fab76e3c0206af7484da7240cd55e661a8e0081a91c29b69a010351780d6e2d22669f6f16d458200d32d981b484c99a52aa03810782b4854aa6a2090368e28a0d440040d16cf89ac70881a209a3368a511b40b1f46d1410067ea320d422410cf844b5ac404819dd821b686505b39ef9a6d0c027670de42d611814cd93945b4208019ac7173382491b324ce96d04100663198cce0280cac131b02804c1957a61db3809032ad8bb90a010055591710ce01e0aaad2cb828030915435080680204aa528990f00286347d0b40e0040a67f1be82c007810f134d04000e261cc69a60001843340b9014002c78619661900048ccb02720500082a14448907000e042608a6cc001602471107080028d083211b18003220c42e30a0003411444a6120004a41986201c000504260940400000080000008 0x1b0fddb0fdd5f3e55f3e52e7dd2e7dcb03d8b03d8a0be0a0be040fe440fe4400884008840068400681e7e41e7e40000120ef3bc81a067f1fc6f9be0300c0023467cf804c03300cbf32fcc3ff0ffc3fb0febb7aedeb016c05affebffac2ab0aac06b01a3a68e9801e007d03a81d400a00482a4152040068037f0fc2388e2348d1fc7f1f87e03e0f83c0f00200800efd77ebbe9df4edef6df7edbf6cdc66e24012008fd470a3787c93e488244121fa0e6073037a00d006c7991e63428d0a001dda768fe3f8fc3f0e0380de378010040077fbbfdbfedff612b095838c1c5feaff5648b2458fac7d43ea1f093849c23b026813407c00ffdb3fdb3edfbedfb8203820381f581f57407740773f573f56e0b6e0b6df76df7000500008f23c8d234802007e1f8108420f03c01806002489223a8e8441103e0f807f93f2606c0d7f4f41e83bd01a036c1760baffd7fe81b40da01d00dfa6fd3009804e7ef3f79f7cfbe3631b17fbbfddfeaff57ddbeedf72fb95e1af0d776bbb4dea6f4b965cb1e58f2c01e00f92e378360d7e84c1303d03c0f8891122044080500900200001dc3ee1e01f00f7fbbfdd826c135ffaff982cc165cd2e688444221fe00850d285742b8f6c7b4fd67eb31d98b8c5c5fd2f80002024047fcff9042083fc7f80600c00103381540a9878c3c61730b97e0bf03fd1fe848824412009000014283d264ebfd5feafd57eab795bca0250127f93fc90448223fd1fe8e04701786bbd10508283f81fc00a00500013263d1e3e509424980e037f055138078101e3c081004f93ac3b0b401003f4fd0460e00c030011223c78204008fe38805fa110440f40701ffe5febefa77b60cf067830c185ff6ffb7fa39b5cccdff6fc028813606302e001800c000ffffffe38c8f18ac42788330cae18ec03180630096012bf2747728ead19ea32f3f827eccfa29f36802c10281fe000fffc52a5326060c033c671c5588efedfdbef7de4047984506e023fd50ea012ca5249891516a2641e820f89ea3561542a04f09c01f6f52ba9e3e21c9ad4d30d8bff3fb7edf9fb0a62919ae6b996658be28801f96eca32706517807aa4444442200fdbf0fc3c2aaaa39f67d9de777e0b12a855138450f807b7526c67ee192b4670a8e0ff7dca28a288e3d4aa9fff6b6df41af5bf5051942cc72fcb128c9521c871ec7b1bc60fcbe4d9a625913c4b8e0348c42d8721283c03fc3399ccb65ae169b158ab95c9347dfac11ffdfbdfbd6a54664b88f5b3160ad52548911224074e9b2834407fdf8f7f2f1ecebc0bfbebe7fdbc7c7c1c1a09c9b96958e8782817a736c6c686762615c5b5655504f4843423b3b352e0100 55 10 13 3 5 49 778
def keyList:=(List.range 778).map indexed.1
def stuff (base:List Nat):=(indexed.1,indexed.2,base++gateSchemas keyList 0x24a249249249249249249249249124924924924a4493244912492492495092492492492492492522492a12492494892562492492494949324892492492494894924924922492492492492492492492a12492492492494892492b124924924ac9244924924924c89249249124924924924924a4a12494924b6492489322492d224912493b2492496c92c4924ed9124926d26c96924db6ec6a2acaaaa4936d24906d369309269365936275564249154509244b29349168921061)
def watchBits:Nat:=0x3eaa6eabfeebfebfebf686db5f6db66594e9a8929484924d32db2ff7cb66b693dbd12ca624924934e13336dfe9f7cd7d1329b71124924d5e015f4cb4659a5bf5aff7f8b25b264924924b65a2cd127f6fbef96df249eeabd649259249a6afabedf45af7724931aab893755f11e004800fea9a9a2d1aafa00aa6e8c4a4223db2d14dfa63a9d7fffefefe21deeaebdffed756f65f6e7fe76bb63babdf7a37d4dbb7cd45eeaaaa4a9316ebf667d349ecd58d4bdef669e34db6be9a7aeaaaa55556aaaaa95557d5675a5655555a7a7bbeaaa55556afaa95555aa556aa955fd092494acdecad57af55d5eaad54b4d652b3bb5afafeaf575eeacecb497eb7fa7dbeff7eff37b550996df1451709e49e3e1d7faf6c88d6fefff104b6c28df08517c6406ac286427ff9354fa95922e4b2d1c134c330705942d1f3eae20aa9987896ad05d5b555454a289a3cd53f4beb5485ddad49f6ef2bca

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 1}(V:Valid S E T):False:=
 SmallSlotCuts.rejectStatic (by decide) (Or.inr (by decide +kernel)) (stuff (keysAt 1)) (readPlans 261 (plans.take 631) []) watchBits (by decide +kernel) V
end
end SchemaQ1Packed
namespace SchemaQ2SamePacked
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay SmallSlotCuts
noncomputable section
def S:Finset F0:={0,1}
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 2}(V:Valid S E T):False:=
 SmallSlotCuts.reject (Or.inr (by decide +kernel)) (keysAt 2) 0xb129244adb50b12555cb2d31cb2c309244945524b0c215145124975524a0824912412d22db6d869ae3965860aa8948ac396504090514d34934d64db5534d228b5d72cb0c14520820835515c76922892511cb2c30aa2396586082112aa2a8a522aaa5223a6926db6cb4922492914da44929129245b6d92912492d928948a252249492249488c50a892d92492914432c904124924924924924928924a22924820a28924924124925028925128a249444924924904824924924124920924924924924924904824924924924924924924824924924924924924924924924824124924924924924b2492492492492492492c9048249249249249249249249249249249279249 (checkPlan_sound (p:=(readPlans 519 ((plans.drop 631).take 1161) [])) (by decide +kernel)) V
end
end SchemaQ2SamePacked
namespace SchemaQ2MixedPacked
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay SmallSlotCuts
noncomputable section
def S:Finset F0:={0,9}
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 2}(V:Valid S E T):False:=
 SmallSlotCuts.reject (Or.inr (by decide +kernel)) (keysAt 3) 0x10912425490872cb0c244244ad4acb32b6d4b6d95d72cb0c2cb36d34cb2d35cb2c30b244968a4512bac9265b2db6db6aa6dae3b6c820ad514ca4524910cb6db5576d944a4db6d94412490414412490414452490414552490414552490416924496cb6db25b6c92492531492c304929105524929124924b6d924924948924b6d92492b52924894896c925224949244929124b6492514492492492492492492492492492492492d924b649244124924924924924920904924924b249249249249241209249249249241209249249249249249249048249249249249209049249249249249249249249249249249 (checkPlan_sound (p:=(readPlans 437 ((plans.drop 1792).take 951) [])) (by decide +kernel)) V
end
end SchemaQ2MixedPacked
namespace SchemaQ3PurePacked
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay SmallSlotCuts
noncomputable section
def S:Finset F0:={0,1,2}
open StaticSorted
def indexed:=pieceData 0x885016823d87735c80d680bd3a675c60867f3ce2685850d67dbc95675830767c3c3d68540076793b576a40862677fab5723110c6773a9267301686763a7664300676753a5a642c0006745a066e2916567359e36528000671f96b6c2056d670f96b601c50166fd8f36f1c00066c57ca6b1916e66b97ca601870266b37b06d1816866a379464180676693778641486d66837786014000667f76d8b1116c666f75f621110c6657712671046166276156b1000065ff5446b0d16565f7538640c40165d347d6b0c30165bd42d680c1086595395680c007656d2fd680910c65612da670880265492826808000651113e6c04f656509135630486d64f9135600480d64e10e8670476c64d10da620466e64c50da6004461648efd66a040006470f3c6b011655458ee40800f65543ce626a008026402d2e0b0076263f0cee080060853cac4c690057063c4c3a690056d53acc03050054d5394bcc050050d5380b720a004695364b1707003675348aaf08003475330a6207003075324a3f67002804318a26650022c3308a1862001e532e89730b0018742da95b640016842c691c070014042a088c080012852988806400108527881707000e0425a79909000c8323872907000a5420e689080009811f665d640008041be585080006c21905010600060215c4520700054114a432640004020fc302080002c10c826c0600020208a19a07000141076176640000c10420e00600000100000007 0x47ff46f0a0de141bc1ab77f660bf67d954fb2a9f63a3ebf6408003dfffaf5ebd7af4f9f3e7c0212121211e9e92120f8f803d7af5ebd7a7cf9f3e010d0d0d0cf4f494947c7c013d4f53d4f5384e11f47d1a468fb3ec4310c4310c3d0f4250941f07c004001cfffc3e008f7fb0e00c37fc0200808020002d0203e7c02aaaaa833333302257895e2558956217885e108421006fd66c66c65ed6ad5e96e96e96795ff7f630a86150c29185230286050300eb4d69aa73be77cd98eb1d62fbfb7f6f924e49c8ccfa0c41882dc438870f41282503d01a03698b4c5aaaaaa0cccccc08015547cf9f3e7af50203e7c03c2784edbcbb025f07fcff9f9bc1782ed9c23846f2d1da3b3c32c658be93e02192b25631be4b09612b350aa153b2484908e505a0b3f81682d03fcc0fe3b1f63eb498530a5bc8590b1ea2444887b02e05c003ff8787710d0cf6907a16177d7d7d7d7d7d696909090908f4f490907c7c0181818181818169690d0d0d0cf4f494947c7c010203e7c033332de3e3de94948f45457afbafbaaefb2b12b12ab6a1ea1e9c292a92a8ce8368367da3223222e57e89589588ec7f01681680ff61ebd7af5ebd3e7cf9f00aaa3f5fd7c5f17c5f17bbeef89e277fdfe0b82df4739ce6dd916457a551544f40f03efa2d45a8b19632b7512a253d24c4988f5079ff9d968f8872726c6c060600f0bc2e2388e1b86d23487f1fc018060035deb4d5ba9b506a0d35a6af64c497b2da57ca995328e51bf557aad9582b0554aa8fe0b516a2bb3f2306ea92927a7becbe5f2f97cb45a2110884421e8f448240f87c0091003dec6252630c607bd8c4a4c618c08421082a0a812047f9fe01f665bd7ac58a54a64c0c1804642bf3f3c3c393936360303007efde3c72e5b36060c0254a7cf805acc60eaa883504dfdbf474c9fd3c2014027ecfd9cd08a0f803eeeeeef0d38b15cb934380f6efe9e9e3e3ddddd7d7d0c983837d7d1e0faa0f1e3972d9b3366c182d5aa7303fd1f4f376395bedf6cb6584bb3a9b81ffbd7af3d7af4e1c356ac992f5e0f49493d3d3131252519190d0cfef0eee0d2746659fff554aaa01e5dddddbd3d3d1c9c9bdbdb1b1a5a5837b776f6b231506f8f43c1fa699df7d55552cb2c1040db6da660e303ffc73e5b7669d3a74e9cd9b366cd4684b9474e0f1c0eaa955403675b3f23230b0aeeead6d2bebaa6a20e09f5f1d5b9adada5999991351918fc6c68343030140f7cf3caebada698e379e7996594d234c145040f9efb75ebc78f1e3b76eddbaf5e9cd9b24f9d26419182c5840407eaa9554037cf3caebada698e375d5d74502ca286145040f3cb96cd99b364c993264c3870e1c3325c68b15f37366858b0808080 56 11 13 3 5 75 1054
def keyList:=(List.range 1054).map indexed.1
def stuff (base:List Nat):=(indexed.1,indexed.2,base++gateSchemas keyList 0x2492492492492492492492492492492492492492492492492492492492492492249249252492492912924492d92496db6c922492492b6db649489249124924924c89124924924c892492db6d92912492db6d924a4db68a49129124b648924924924991225248924924927648925124924924925224924924edb6db6db6d228a6db6db6db2c928a48924492492492494492492492494925b24493b6db6c96db6cb29b6db25b6db6db6cb6cb1249249249251249249249492449a69b2252484924a49126149234c291a6932949234c2524ad492b129655b6596596bae5965969a6596aacbb65965920a6d9659658ea924925ae895a6a49589256256ca9248930a491a6148c309869)
def watchBits:Nat:=0x2aaeafcaafafbeafabfeafaffaafabfbafaffaafabf65175d26aaaeebaaa9aaaaaffaaaaf922ea4cdd5d755d5551774ba75a4d57d7ba8956d557ddfd755e0001f5dd55d554d55755555555c4f77bb5d44d51355ddaed74db114db7926d34d44a26ab249a523575554e5df5575555f55f55f6ff555554d55556aa6d36b26a6dd53289249575544b7d44554e55547155c35555557f5555539dd556f5565659ac944a4447bb5d6ea3d51676e25d5554ea5fd53eab557ceb4fc3f75f35494b26a9fdeaf55efbd5f5575542d28d755553f5c5117abf5aaaaaaaaf6eaaa8a2b796eaaab7d757a42775feebf57ef7cfaf9e7ebe9f69472b332aaabfdfbfabaaaa8aaab54ab54ad2b4bfaeafffef6aabeabf2abfbbaaeaafaaac3fd761ecc8f5b489a8f65235175277f0d9f4c91c37ff43a976eeadeba9f68f5feaf7fe7bfd34f19d0f3b1d4d3b7d33b78afc85567535dc49671059dcd775159cb2924112082048d30b20912643ffaa67ec11fc18f19c4bcfad806bd4ad9d663e89069627f3d1a1925f1cbf785197ce666309a54b553d8b1e4979507249e37f33d09fc3367e738eaad5d7dfa9010c74c0d5928ffc82bed529e7fd55d57fefb9d6aaaaaaefdaffebfbeaaaa97bdaf7beb7fd7fd13aeaa940280eebfebc0f34e82692004e07db8783cf712c69c7c75faaf7f1c401da80b00a7807f00b55e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 3}(V:Valid S E T):False:=
 SmallSlotCuts.rejectStatic (by decide) (Or.inr (by decide +kernel)) (stuff (keysAt 4)) (readPlans 714 ((plans.drop 2743).take 1549) []) watchBits (by decide +kernel) V
end
end SchemaQ3PurePacked
end
section
end
section
end
section
end
section
namespace MixedAtomRank
noncomputable section
def hashRank (k:Nat):Nat:=
 let z:=k*73244575
 (z+StaticSorted.atKey 0xbe005469f904c80418806588004003fc062019b1085016178a5abd2e4a750f8ed040000900f4004500580d04ee0000b02925e000590a12b4265029af07c0243b2362f600c0a80061400c208b002a1448003c33212c1b8750001080906c02c2dc1a1070b00412c05b00e3440006603a250e389501c000630023d202c568e51680184a98a54638c0685813a0004911713e0a4550001040f0000914500601f00000a190000074060018f2fe0500743700801a3e8ec8cb0a01f0318201081911e8160ac3c557c5200075c550710000481805e0360000382e04c53c04a820ce1044803b01a0616e00014e00000000088294468831f2018948c41940001900a040000050f60062586e80259e1981101703c0580003900e088140002740001a0202f613c0b84313e008c40361882d40003d000000518000a04e86f8020ae0440800b0900004680006e2498e000106000258312560b59501d3d8314418c405a024678020340d86a86510e10411012000388e181c1ae0000000008e0900f0291e6080000b60ce3d4090c0006000128020043cc2c0001e849c208390200000505c1bc61c6200b0001d88c000180000098081160bc008b008c4b02001b3923283483a0000c4000494e80000107100a1fc0000a18619c8881f4180002b80e004000030003b01081d1c51e600c128000281b0cd00c0420001b1f51c60e07f800062004098961100040a82e00639808001306024020c800e018f58040a6080440000763a02280305c0000002f0080005286505c2b44882700202c3b01d0840008b0090760401880a3c210c118a70284ec1100e000000000000060740704d05607c00097070024000020da4801903800203c0109004a0880281505e1440000b03a000248000040507580500005c0f0db03c008068230280f85782f0000000700306e2341f800038000000052280000880012a0c44a000148000080475560dcde0040c434c108440e80181581c00000c068040080a4b68110580dc0a000006010490000220d0028a5258200040440240f0000160181bc3080b0443dc1d8003ba04c1801600c05c190100aa02c0002600607c2f81b0460ac0a837000244388280981481981e01e070008000002a8058070960340007b0380480c0300224f40502127e000518270760001580104600c089c60000980f0000341002100403202811002000004200000f8000120ef07a008130080700c40d812 11 ((z>>>7)%640))%2468

def localIndex {q}(F:List (List (Fano.Holes.Slots.Literal q))):Nat×Nat:=
 let put:=fun (d:Nat×Nat×Nat)(p:Fano.Holes.Slots.Literal q)=>
  let k:=Fano.Holes.Slots.slotAtomKey p.2
  let pos:=12*hashRank k
  if ((d.2.1>>>pos) &&& 4095)!=0 then d else
  (d.1+1,d.2.1 ||| ((d.1+1)<<<pos),d.2.2 ||| (k<<<(24*d.1)))
 (F.foldl (fun d row=>row.foldl put d) (0,0,0)).2
def number (d:Nat×Nat)(k:Nat):Nat:=StaticSorted.atKey d.1 12 (hashRank k)-1
def atomKey (d:Nat×Nat)(i:Nat):Nat:=StaticSorted.atKey d.2 24 i
end
end MixedAtomRank
namespace Fano.Holes.Slots

theorem splitPath {q}{w:Atom q→Bool}{u:List (Literal q)}(a:Atom q)
  (off: ¬PathSat w (u++[(false,a)]))(on: ¬PathSat w (u++[(true,a)])): ¬PathSat w u:=by
 intro h
 have extendWith (b:Bool)(v:w a=b):PathSat w (u++[(b,a)]):=by
  intro p hp
  rcases List.mem_append.mp hp with old | unit
  ·exact h _ old
  ·have id:p=(b,a):=by simpa using unit
   exact id ▸ v
 cases hv:w a with
 | false=>exact off (extendWith false hv)
 | true=>exact on (extendWith true hv)

end Fano.Holes.Slots
namespace SchemaQ3MixedDense
open Fano Fano.Holes Fano.Holes.Slots
noncomputable section
def S:Finset F0:={0,1,11}
open LRAT Replay
def A (k:Nat):Atom 3:=(parseAtomKey 3 k).getD .truth
theorem acceptsPath {w:Atom 3→Bool}{us:List (Literal 3)}(guards:List (List (Literal 3)))
 (covered:guards.all (fun row=>row.any us.contains)=true)(all:PathSat w us):
 ∀c∈guards,∃p∈c,w p.2=p.1:=by
 intro c hc
 obtain ⟨p,hp,here⟩:=List.any_eq_true.mp (List.all_eq_true.mp covered c hc)
 exact ⟨p,hp,all p (List.contains_iff_mem.mp here)⟩
namespace Casesleft3
def schemaDeltas:List Nat:=SchemaCatalog1.atCase 2
def guide:=readPlans 1003 (Packing.replayData (Packing.decode [0,0,13,0,0,0,0,1,5,29,21,11,3] [0x749a1d803e31bf753c51ec7dd223ddc2,
0x1efb7e3cff4a26dc731c7fc77d7,
0x1c06d63fd53bfbf1555c4f9152aac63c61,
0xf067ec8f19dd44efbe387677fe0,
0x936f68f9bb3e9eaff04c48e5fef55,
0x1f01465c86c778e0f1a1bec51a9fec4d,
0x26fc490db8ca760d57ffa7f89bf7,
0x66cad3ca67e271fbf0733fc1e9,
0x710fd92b52fbfff31e7371fe26,
0x7bfeebc77fb264723bca57c4fa1e,
0xcddffc1e3a06c71b7133c056e21c91,
0x4d60eb1f7ffbff10ceaf7e3031e,
0x257603836a3a6c1f57fa8f7fd24ea3b1,
0x7f2a4de02691d87d9be9e4371f8d,
0x1920c797e26897b0962571857ed5b878c,
0x10ce7a8ad7fc7938fe]) (Packing.decode [0,0,0,16,0,0,0,169,6,133,0,179,0,571,0,22,4,18,0,0,14,0,0,143,9,0,0,567,699,0,39,489,0,0,20,0,10,0,159,327,0,12,0,0,41,87,0,177,479] [0x49002de72ea8c59bf72e1f93dac15317460c5eda4a9aac9626b35c9d107dded8b9f74404e8bb04c6d88acfdf27b7630e376f588071eae1d309107cd24129e379ac68a588071e,
0x69ec82ae5f8e3b1ce892aeacac22fb46fefa49c92aa2fa767b3d48d923d4d2b1d5e2d82c60b1dabd82218bda692cdd838b2bcdc908d1c80e506931b43e2fc975586361638,
0xd657921803edd15c3dfb45617a2e65f38447728063ad4f1c4df10c819a688f159c229924f007dc6471883fab93db575656112122c5daac4b672acacac2aba6ff7442b824,
0x1440f78be4f55c900a74427da71abae9a4c6b5c2d3fec06abd5937a03eff8c755c91d10d1d575656113c37beae6bf43fb208a5c3ae98469749e7165d1d734,
0x7d27a6e6884e0cbab67fa3bf27a1f8876b131aae0f284aa6563e484610e2c33beac74272361f6b4cc53243f11d80015a7688affae169fcdffc4392a7ae927bdff5,
0x377c3dd1a85ec1fed8b9ff9417b32ecbf9478042c98a64992fcaa04eb59671fcaa18a0f5e3a69443f18e2c8b2aa0086143fb9a2601eff57029d65945e2414f14c540ad3be5,
0xcc0dfbc4ea48e66ff4046b959ff7b066e52c94224dda660c9feee7dd10124fe31b78869ece25117a58a2268089645219af101e34b2930fe8340569cd357ece3f8ac2f4715,
0x2ed6acf31bbfe0929e11e013af6dde7e566fb7ab246c469a8aa79838bfc50b4c2b36ef620c5324d8043a687224d987ae0f51dfdf2735b05283959cdcdaa7a1d10d831713a4e7495e6b,
0xe3478a41afc4e1bb75c3fb7c5d838b6cfec4fcecf9bb05373bfae37281135661fdd08064292358e2c9e1bdf576cd90968ec1365c224566ebee8642c0620fb758b,
0x31d43089ac6db1c02a0b22c062bb3d95b4311c32d17ab6ed122314c93b55730a20df8ddb1958db624137215636afb6269f1995b768958ba4117b44807228e1879c586,
0x8154b27a28fcd3399a0cd266a3bdae71a5890f093cc051d3180aa184c97dff600c3f9f86118c0130b7f8db9fd35d0822b7d89f8a4f6124ac401ba32b1b6c7c677882,
0x4ace5d4f674aa68fd6c698a2bc1a692a692069234d1c3cf187a631b98e4c766bf36219056160c5a95d80758f47eba2882ebe1dcae280fcda02909e2e113a100ac1d730e1fee5a7e2127bd,
0x2574c2b4560d890fb9a7185e0cc440b2a9578fca255e13477fe21308822b3202093465ab4deba9457814b8903491a68e607323c71a65973ff9246985e347071a9436f79629,
0x93d17abd0c32734921831b59b99c5ae55e1af561e6b98b70a34ecae30f345e9b18e0cd266a3ff205e036240d47993d17abd0c2ffb7d0a512d2d158a31c56a57,
0x1cc9b2fd295c4704f55db3ebe7167fb1c42b81093c57fbb2be1208387f925561e5279b2fd4a1b7e49086acb6c28d1f2413bc0a5e084a172f01b220fba2b55d113ae35621,
0x29160e2eff43614d0d6275250c314d2a5b69a881e50d26d79e54bf3719e018b8bd0c26fbf947bae042692b9045]) (Packing.decode [0,0,0,12,10,0,8,0,14,16,0,0,18,4,0,20,6] [0xdf43f0ce515c70dd514749a56e5b46a80a7629eb136ceb5dc1e6a8c516da1b7c24a80718f860701127b02a82c40183dfe75891fd5411ee7,
0x2a7849c9c1494b8b4f39c808c1a831436568fd161fb82357e9c75ddc16c46856e0eb9d63a4629b43b64f42e105a8a975ea4609476abe4bd95f2657,
0xbe46c329056c4dc94895f8145619867690da139bf20752a428c252b8e602fa6564049a55f72a9a4eb51673aaf5d2be5540fd564aa94f392a0918dee495bf35e,
0x9cfccecce0f4dacccc26ea93c4d2c38437bfd54919bd54901b49d882f31a7d4e14bbd378420258430442023af2b80b525b8b617bc2984f4178cedf37383b0400f46914e41,
0x14b4ad7fb51bbc0e7e368f7b37bc5b99b7584c112dd9c1196c41e44beb1d80d57ad76d62de366ac61126da3a9d46f4c0d4bcd3ac44dc6fd01712c17d46b2dae1cbd993eb,
0x722bf109e520de9a65e11b80c2478bb8b3b83fbcfeda482a3bb0484e8ebcd504c9919963d420aeaa5b1e78c9ac645b11d552d2382c2cadca9e4f9238c33a65c3dda1,
0x434c409e6fbcc8f7459add684eff01cd1e6d52ba9be56f1ac204a1699eb1959b5c3789bcd3]) (Packing.decode [0,0,12,0,10,0,4,6,0,0,18,14,0,16,0,8,20] [0x124cd3ccddbee5f90f8706b76e8ac6fd0143f014115f9422d799634bdaa5d4b715c332ab98db49c45a2c58995017159113e8021c58866ef0a22348853f28766e682f19fe])) []
def guards:List (List (Literal 3)):= [[(false,A 1634)],[(false,A 1698)],[(false,A 1682)]]
def legalRows:=((requireSupports [7] (parseTheory (q:=3) S schemaDeltas)) ++ guards)
def index:=MixedAtomRank.localIndex legalRows
def formula:=StaticSorted.formula (MixedAtomRank.atomKey index) (MixedAtomRank.number index) legalRows
def watchBits:Nat:=0x3fd5f555575757555555fdff3feeabf7eabafffeafeffffeaaabbabfffffd57d55554bebfffff7555dfdd55fffe7ffd0f7555d3c5f97f4cdb66d57f55d557557555d555512d5cd535555d555555d5dd55ea61bd57ffff55557d77755557ffd5557926555557df57ddd555553557d53aef34d3eeaaaaaaa9aaaa27dfeb9abaabbafadf7decba79aaaaaafaabeeeffaaaaa66eeaffdf7bbf55555d53d45bbf16c97fbf7b66b7fbfd1ff792ddb4ddc926aaaa6aab94c32c5fd6cf6afbfffdfe975f57775fec794fdefd6da7e9e8a2fc76fd555553d54fdf7f7f3cf775dd55f755f5d55ef97baef30ae3b783731da4c17e38a1b93eea18679ff9d55557dcddae8a3eeeafbbfe7f2aafcfd67f39ccf39fd577557ee7e9ff9ff2fffddd86829d38cc6f4c37de78290340242e898859b8b16a0138d7bb359edbfffe7adfbf755eb9d315dbcefbf5d7fff575ffb9f45f3d5c2059b37f6e66c5530ca569b54831fb5ff4704b044403ee7ea55487ffebdd28c33bf7bd6a80399fffedde3fbd55557fabe83086bcfff736eff7f7f17a3fafd7ff5aaaaa5aaaafeab3cfa8d55ff0dbf01206217d7d3ebfd57effdef334e92545dddff59fbf6eff7b367fefffbb7fffbf12aa70418bfee74733f23a48a407fefbf3db973b954feffffdd75d74f77550195f55d6ddf7fff555d6a9feab6d54ae48fd4bcd75bd55555cddfda2863c1540904c1f7f9f434e7cbe9e99ed64a75fadb5e
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem unsat:¬FormulaSat formula:=watchCheck_sound (w:=watchBits) (p:=guide) (by decide +kernel)
theorem excludes (us:List (Literal 3))(covered:guards.all (fun row=>row.any us.contains)=true)
 (w:Atom 3→Bool)(hv:∀s:Schema 3,schemaOK S s=true→∃p∈schemaClause S s,w p.2=p.1)
 (hot:∀x∈([7]:List F0),∃f:Fin 3,w (.value f.castSucc (singletonTest x))=true):¬PathSat w us:=by
 intro hu
 apply unsat (StaticSorted.formula_sat (by decide) w _ _ _ ?_)
 intro row mem
 rcases List.mem_append.mp mem with base|extra
 ·exact requireSupports_sat _ (parseTheory_sat schemaDeltas hv) hot _ base
 ·exact acceptsPath guards covered hu _ extra
end Casesleft3
namespace Casesright3
def schemaDeltas:List Nat:=SchemaCatalog1.atCase 7
def guide:=readPlans 756 (Packing.replayData (Packing.decode [0,0,13,0,0,0,0,1,5,29,21,11,3] [0x7df9cedfcf699fcef7f9ef42,
0x3fce9ec1ebfa7e6d076ff7ebf,
0xe7ee63bde719ed2bbf726aeeab07,
0x7a7cef7f3ef4ffc9d3fb1c9,
0x3eb7f3c67fe9bf07fa633f63e,
0x7bda799d9c1f3c7c633dbffa7,
0x7e7ecfbdff8f33c73fea9351,
0x7ff1c1bf77330ed41dd3066bb3be,
0x33ffe3c7ff8f898fd80fbeba6a,
0x433f233defb9ffbfecaae3cade,
0xcf91f7f24b7e8acfdf127fb5f1,
0x1381a38b8e3dbcffbffd9]) (Packing.decode [0,0,16,0,20,0,0,151,771,10,0,14,0,18,0,0,22,0,6,753,0,12,0,1049,0,8,4] [0x6a8a4f1527c22ae2195cd47c37aec3c8f6521b5f3a3696d7f78d5f2ffdb69ef5023771bf0f8945866a0adbfbcda2ef3a4e88fa3850cae6a3e056c1db33c5217b3ce9321b46b89,
0xc0280d3b79931da64787bebca7e72bbe8ed535601323706d2dafefb7ccd4d14d54d97fc037c3dd6c4d5cd54d919345242e2cafa8df5155d34d0904389145f544d346db5fdeff8e099db46b,
0x1459aa9b2698646b7c708d29015cae9d785f3c38962f7bc01fdcd5b2ab8e146df672bb4beed3af2d4595d1680ae9ae87c2087863fbc4df19317178e8360eeb28c98bc72b234246f,
0x14566bfb130bf26b4414ce6ce63d10e31a618190fcc0301a035596c710f79c4568e64c2b87d070a428b07ab2da0d434b6ede30cd5ffbaea364637f82e68fda3a7db61f5fed8dd6c76f5611eb8,
0x1353914ce6ce6b28a18c41af30e6c0d8cd10f787388e327e011332c4fd47977bb30c7130a4242a0de71015ff931ac437e58115b2309317448a6735abd918c473e8f74d283973733588760,
0x621f1398729c1d1e3636c08b384767312299cf4b96631a2f31b99ac43186fd72aaf29e96db1860d888618d621b1331f469750a673e5dd166459cd8995115517509a7ab77cd1a91c926a36161988,
0x2e74e8d643962ec9fed80796c2bff1003feeb6d470390e15f7e3b58a5f3a03559e20e84b71dbc76b14b783f1bf0f7c6186117e5794f59b047e779aa3bd06fc4d6e0c61a3ba2109a9f46b83,
0x56584080e29a12cca3d7d62970b1d766d37f0ed06350da3843b56da65c7c3a43c42024222dacb679fff3db597fecf390e15c31b700ca3ace7f7ff1481dbaea3210c0e64fe4cfa6783b,
0xc0860739453e6d1da0e04b5b78a50b50c50d50e45dda18d067ddbf2665b36bf44b00395a932f6fc9b0144ded07a833fbff6936998cc1bb4618eb4d3320c4d54d959b476ad68618ebf9,
0x556010c0d0132af9c062340b3fa1cf959fdd00ebb022e23404224580d41511cee6b50ba272f5d75d85db5dc5dd5f36a1744e5eb010ec0564fb757a2e866215db4a8b148e7737c99f,
0xaaacabd7cd894cabbf2eb129995131164f64a1c596181ed4479effbf3920a36615ebe6cfa4b44effb7aff3e1dfde2e5dfc654f075793ed970c0c8fda1832ae2164b9161988b193,
0xcdf9cc5339eb4c0218181c79f551d7b9b11baae2075f699572f1e2a2781cee657fd0c0e191c35387e7100e6be7f7a85d1397aed0c79f0ec78fb7]) (Packing.decode [0,0,0,10,20,0,4,16,0,0,8,18,0,6,0,14,12] [0x15a3d036e4e9183787a89b8c4cf530d02800231d8f6197c536c86e1580e89d056ce3c5f079fb3ef704af5d28e40c7ef8350f678c9e0f07e354206b2,
0x68ac0d4f1cb5c04a4d09123339eebd577b30ff8b1c26cf8fc753af47257a08d42a7d45a492e7b96ea1123a44146ee805be41d51983505abb1821ae9b95e5d8b48,
0x12d42b444b50a512a86e335dd547a465060bc2228b0ec6483326138129629580024200cf7b48825837b2f552008c5e98d8e91fab4a8a9fc42f26d625c0b35aebad5d,
0xa8d6dd5e226e4943b46dd8dc84b3e312509aca2d861d4ca494b22978988948ab0007677fdfddf0361b888cc7]) (Packing.decode [0,0,14,0,16,12,0,0,6,0,10,8,0,18,20] [0x24cf1aa6a212b722f0f70efef7acded5bced6e1c18dc60fcd66506])) []
def guards:List (List (Literal 3)):= [[(true,A 1634),(true,A 1698),(true,A 1682)]]
def legalRows:=((requireSupports [7] (parseTheory (q:=3) S schemaDeltas)) ++ guards)
def index:=MixedAtomRank.localIndex legalRows
def formula:=StaticSorted.formula (MixedAtomRank.atomKey index) (MixedAtomRank.number index) legalRows
def watchBits:Nat:=0x2eaaab5555555555d57d55557d55d7deafbead77f7aaeaebdadb54aaabaf6bed52aeaaaaaaaaab373beeaaaaabaaa9aaaaaaeab556effafff9757dd555575aaaaaaaaa6bffff5fffc9aaa26aaa9bee7bad8924d7774d124bf66eaa26aaabeeeffebeaaaaaa6a896aaaaa6aaaa6ad551313554d56aaaaaa6aaaaaaffffaafaaeabaeaaaabbbebeabbbb9f49269baaaaaa5aaaba24a28b249251d2aaaaaaaaaaafaaaaaa633767ebfaaaabaaaaabbbaaaaaaaaa6f1e4b44b2eabaaa9eaafabea6d1bbaaaafaaaaaa6aaeafaad55323dd1a4ba99baaaaaa6aaae8b75eafd2fb7cbb6d3ff6feeaa39fbaf66ba6dec49aaa26aaaa6aa64e784796b2753c537fcb6cb6cbe4d553552aaaaaaaaaaaaaaafeabfde3ce13fbf3b9b689a7f2964dacaaaaaaa9fbafffaabaffffb6bbaa9925a24be596bfeaaab7aaba9b3fdf4a751a9a2c859fa8243294354b5455d404157da48716f2cf182dd1c6d5745ed37ee054c8eaafafeb4ce91554fe51dd089f7727cdaa275d1f0b57e4b26f3d57b698faf7f1304ffff1aff5cffdf98fb55546aaa2816f1fb4cf54632f233786f5be06f9b52a994263094a8e30fad8855550d7d785d64ee9fbff2d9bfaafc9ff4077fd6edb177abff889cf5aedfea8c0c202089b15c104e8bfcccea28154dea23ea80ef2eb3030e8186fab80a068c6d67b36948114ffeaaf54a901861b3049b70e5335403018c273d38066396cfd557ee9849bef76f4402c227fafd7f3c67f67fffad5555557f80857f51a3dff676b19f81205f574eb5fd57fe72f70ec336f7019c500780a2061666bf39f7edf5a7efbff2debbfffff37b8aa1d5cedd95fbbaf905e5fd55781359ea7517a73622fc58cafbaaaaaa7dd5bbbaaaaaabefbaaaaaab49a6ba7aab54755587be6babafbeffff74d56dcdeba045d539475d4a55f5d4ed5555554a25fdd53ca00d89d52b76defafa7ff8effdb5ae36bf3bd7eb6de
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem unsat:¬FormulaSat formula:=watchCheck_sound (w:=watchBits) (p:=guide) (by decide +kernel)
theorem excludes (us:List (Literal 3))(covered:guards.all (fun row=>row.any us.contains)=true)
 (w:Atom 3→Bool)(hv:∀s:Schema 3,schemaOK S s=true→∃p∈schemaClause S s,w p.2=p.1)
 (hot:∀x∈([7]:List F0),∃f:Fin 3,w (.value f.castSucc (singletonTest x))=true):¬PathSat w us:=by
 intro hu
 apply unsat (StaticSorted.formula_sat (by decide) w _ _ _ ?_)
 intro row mem
 rcases List.mem_append.mp mem with base|extra
 ·exact requireSupports_sat _ (parseTheory_sat schemaDeltas hv) hot _ base
 ·exact acceptsPath guards covered hu _ extra
end Casesright3
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem impossible (w : Atom 3 → Bool) (hv : ∀ s : Schema 3, schemaOK S s = true → ∃p∈schemaClause S s,w p.2=p.1) (support : ∀x∈([7] : List F0),∃ f : Fin 3,w (.value f.castSucc (singletonTest x))=true) : False := by
  have blocked:¬PathSat w []:=
  (splitPath (A 1634)
  (splitPath (A 1698)
  (splitPath (A 1682)
   (splitPath (A 1186)
   (splitPath (A 1602)
    (splitPath (A 1122)
    (splitPath (A 1170)
     (splitPath (A 162)
     (Casesleft3.excludes _ (by decide +kernel) w hv support)
     (Casesleft3.excludes _ (by decide +kernel) w hv support))
     (Casesleft3.excludes _ (by decide +kernel) w hv support))
    (Casesleft3.excludes _ (by decide +kernel) w hv support))
    (Casesleft3.excludes _ (by decide +kernel) w hv support))
   (Casesleft3.excludes _ (by decide +kernel) w hv support))
   (Casesright3.excludes _ (by decide +kernel) w hv support))
  (Casesright3.excludes _ (by decide +kernel) w hv support))
  (Casesright3.excludes _ (by decide +kernel) w hv support))
  exact blocked (by simp [PathSat])
theorem excludes {E}{T:Tables 3}(V:Valid S E T)(sup: ∀x∈([7]:List F0),∃ f:Fin 3,T.value f.castSucc (singletonTest x)=true):False:=
 impossible _ (tableSchema V (Or.inr (by decide +kernel))) sup
end
end SchemaQ3MixedDense
end
section
end
section
namespace Fano.Holes
namespace Physical
open Finset Surplus Selective Selective.Five
noncomputable section
variable {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}(pos:Ticket D b≃Fin q)(ord:Ordering pos)
def whereRaw (T:Tables q)(z:F0):Nat:=(T.host (Fin.castAdd q z,0)).val
theorem view_where {v:F0}(iv:v∉aW 14 D)(A:OwnerView (net h hb pos hD ord) v):
  (net h hb pos hD ord).atWire A.site=whereRaw (compile h hb pos) v:=by
 let s:Cell D b:=A.site
 have nm:=(raw_name h hb pos s v).mp A.tag
 have id:portID h hb pos s=(Fin.castAdd q v,0):=by
  change (labels pos ((s.1.lift s.2).name h hb),port ((s.1.lift s.2).reader h hb))=_
  rw [nm,labels_raw,PSlot.ineligible_port h hb _ iv nm]
 have c:=(compiled_cell h hb pos s).2.1
 rw [id] at c
 exact (congrArg Fin.val c).symm
end
end Physical
section
open Finset Surplus Slots
noncomputable section
local instance (i j:F0):Decidable (aH i j):=decidable_of_iff _ (aK i j)
local instance (v:F0)(r:Fin 35)(c:Fin 56):Decidable (OneDifference v r c):=by unfold OneDifference;infer_instance
set_option maxHeartbeats 0 in
theorem single_port_flags {q E:Nat}{T:Tables q}(W:Valid ∅ E T)(v:F0)
  (one:T.live (Fin.castAdd q v,1)=false):
  let p:Port q:=(Fin.castAdd q v,0)
  T.live p=true ∧ (∀e,((ends e).1=v ∨ (ends e).2=v)→T.row p (flagRow e)=true) ∧
  (∀f,(∃z,aH v z ∧ testInput (criticalTest f) z=true)→T.col p (criticalTest f)=true):=by
 have get (e f:Fin 21)(diff:OneDifference v (flagRow e) (criticalTest f)):
   T.row (Fin.castAdd q v,0) (flagRow e)=true ∧ T.col (Fin.castAdd q v,0) (criticalTest f)=true:=by
  obtain ⟨j,r,c⟩:=raw_demand W v _ _ diff (by rw[row_flag];simp[flagTest]) (by change f.val<35;have:=f.isLt;omega)
  have both:j=0 ∨ j=1:=by omega
  rcases both with rfl|rfl
  ·exact ⟨r,c⟩
  ·have live:=(W.rowSound _ _ r).1;rw[one] at live;contradiction
 have rows (e:Fin 21)(inc:(ends e).1=v ∨ (ends e).2=v):T.row (Fin.castAdd q v,0) (flagRow e)=true:=by
  have geom:∀v:F0,∀e:Fin 21,((ends e).1=v ∨ (ends e).2=v)→∃f:Fin 21,OneDifference v (flagRow e) (criticalTest f):=by decide +kernel
  obtain ⟨f,df⟩:=geom v e inc;exact (get e f df).1
 have covers:∀v:F0,∃e:Fin 21,(ends e).1=v ∨ (ends e).2=v:=by decide +kernel
 obtain ⟨e,inc⟩:=covers v
 refine ⟨(W.rowSound _ _ (rows e inc)).1,rows,?_⟩
 rintro f ⟨z,vz,zf⟩
 have geom:∀v z:F0,∀f:Fin 21,aQ v z=true → testInput (criticalTest f) z=true →
   ∃e:Fin 21, OneDifference v (flagRow e) (criticalTest f):=by decide +kernel
 obtain ⟨e,df⟩:=geom v z f ((aK ..).mpr vz) zf;exact (get e f df).2
variable {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}(pos:Ticket D b≃Fin q)(ord:Physical.Ordering pos)
theorem finite_read (f:Fin (q+1))(t:Fin 56):(compile h hb pos).value f t=Physical.read h hb pos f.val (testInput t):=by
 let n:=hosts h hb pos f
 have k:Physical.index h hb pos n=f.val:=congrArg Fin.val ((hosts h hb pos).symm_apply_apply f)
 rw[←k,Physical.read_index];rfl
include hD ord in
set_option maxHeartbeats 0 in
theorem validFor:Valid (aN 14 D) (bu 14 D) (compile h hb pos):=by
 classical
 let T:=compile h hb pos
 have W:Valid ∅ (bu 14 D) T:=by
  refine ⟨output_table h hD hb pos,?_,?_,by simp,global_unique h hb pos,
   (mask_implications h hb pos).1,(mask_implications h hb pos).2,earlier_port h hb pos ord,by simp,by simp⟩
  ·intro f a d imp
   let t:=pos.symm f
   have eq:pos t=f:=pos.apply_symm_apply _
   have mono:=ticket_mono h hb t (testInput a) (testInput d) imp
   rw[←compiled_feature h hb pos t a,←compiled_feature h hb pos t d,eq] at mono;exact mono
  ·let P:=Physical.net h hb pos hD ord
   have en:univ.filter (fun f:Fin q=>∀v,T.value f.castSucc (singletonTest v)=false)=
     (univ.filter (fun f:Fin q=>∀v,P.signal f (single v)=false)):=by
    ext f;simp only [mem_filter,mem_univ,true_and];simp only [T,finite_read,test_single];rfl
   rw[en]
   have embedding:Function.Injective (fun f:Fin q=>f.val):=Fin.val_injective
   rw[←card_image_of_injective _ embedding]
   have set:(univ.filter (fun f:Fin q=>∀v,P.signal f (single v)=false)).image (fun f=>f.val)=Selective.Five.emptySet P:=by
    ext k
    simp only [mem_image,mem_filter,mem_univ,true_and,Selective.Five.emptySet,mem_range]
    constructor
    ·rintro ⟨f,off,rfl⟩;exact ⟨f.isLt,off⟩
    ·rintro ⟨lt,off⟩;exact ⟨⟨k,lt⟩,off,rfl⟩
   rw[set];exact Physical.countEmpty h hb pos hD ord
 refine {W with noIneligibleSingleton:=?_,onePort:=?_,located:=?_}
 ·intro v iv f
  let t:=pos.symm f
  have eq:pos t=f:=pos.apply_symm_apply _
  rw[←eq,compiled_feature,test_single];exact ineligible_single h hb t (cl.mp iv)
 ·intro v iv;exact one_port h hb pos v (cl.mp iv)
 ·intro v iv
  let P:=Physical.net h hb pos hD ord
  obtain ⟨V⟩:=Physical.hasView h hD hb pos ord (cl.mp iv)
  let p:Port q:=(Fin.castAdd q v,0)
  have host:(T.host p).val=P.atWire V.site:=(Physical.view_where h hD hb pos ord (cl.mp iv) V).symm
  obtain ⟨alive,row,col⟩:=single_port_flags W v (one_port h hb pos v (cl.mp iv))
  refine ⟨alive,row,col,?_,?_⟩
  ·intro a d incl j lt on;change j.val<(T.host p).val at lt;rw[host] at lt
   exact (finite_read h hb pos _ _).trans (Physical.prior_imp h hD hb pos ord (cl.mp iv) V.tag _ _ incl _ lt ((finite_read h hb pos _ _).symm.trans on))
  ·intro z;by_cases lt:P.atWire V.site<P.last
   ·rw[finite_read,host,test_single];exact V.empty lt z
   ·have cap:=V.bound
    have last:T.host p=Fin.last q:=Fin.ext (host.trans (by change P.atWire V.site=q;change P.atWire V.site≤q at cap;change ¬P.atWire V.site<q at lt;omega))
    change T.value (T.host p) (singletonTest z)=false
    rw[last,W.output];simp[singletonTest,show ¬35≤21+z.val by have:=z.isLt;omega]
theorem compact_witness {D:aJ} (h:a9 14 D) (hD:be D) (size:D.length=27) {b:F0→Nat} (hb:dz 14 D b) :
  ∃T:Tables (aN 14 D).card, Valid (aN 14 D) (bu 14 D) T := by
 obtain ⟨pos,ord⟩:=ordered_features h size hb
 exact ⟨compile h hb pos,validFor h hD hb pos ord⟩
end
end
end Fano.Holes
namespace GateLowerBound
open Finset PEqualNP.CircuitLowerBounds
theorem finiteWitnessOfDag {D:Dag} (hd : ai 14 D) (hc : _B.aq D) (hs : D.length=27) :
  ∃ T : Fano.Holes.Tables (aa 14 D).card,
   Fano.Holes.Valid (aa 14 D) (bL 14 D) T := by
 obtain ⟨b,hb⟩ := b_ _B.aK hd.1 (_B.aC hc)
 exact Fano.Holes.compact_witness hd hc hs (b:=b) hb
end GateLowerBound
end
section
namespace Fano.Selective.Five
open Finset
set_option maxHeartbeats 0 in
theorem four_rows:∀z:Fin 5,z.val≠0 → ∀s:Finset (Fin 7),s⊆({0,1,2,3}:Finset (Fin 7))→4≤s.card+z.val →
  ∃t:Fin 15,let j:Fin 260:=⟨245+t.val,by have:=t.isLt;omega⟩
   (members j={0,1,2,3}∧5≤quota j+z.val ∧ ∀v:Fin 7,safe j v=true→v∈s):=by decide +kernel
theorem four_zero {D:aJ}(h:a9 14 D)(hd:be D)(sz:D.length=27)(id:aN 14 D=({0,1,2,3}:S0)):bu 14 D=0:=by
 let I:Finset (Fin 7):={0,1,2,3}
 obtain ⟨P,A,count,budget⟩:=Holes.Physical.actualData h hd sz I (by rw[id];decide)
 rw[id] at budget
 have four:({0,1,2,3}:S0).card=4:=by decide
 rw[four] at budget
 obtain ⟨s,sub,cap,act⟩:=A.safe_card
 have n:I.card=4:=by decide
 by_contra bad
 let z:Fin 5:=⟨A.empty.card,by omega⟩
 obtain ⟨t,cfg,need,yes⟩:=four_rows z (by change A.empty.card≠0;omega) s sub (by change 4≤s.card+A.empty.card;omega)
 have cost:=case_lower P I A.A A.joint _ cfg (fun x hx hy=>act x hx (yes x hy)) A.pos A.live
 change 5≤_+A.empty.card at need
 omega
end Fano.Selective.Five
end
section
namespace Fano
namespace Holes.Physical
open Finset Surplus Selective Selective.Five
noncomputable section
variable {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
variable (pos:Ticket D b≃Fin q)(ord:Ordering pos)
def singletonAt (T:Tables q)(f:Fin q)(z:F0):Bool:=T.value f.castSucc (singletonTest z)
def knownSafe (T:Tables q)(I:Finset F0)(v:F0):Prop:=
 whereRaw T v=q ∨ ∃j∈I,∃n:F0,v≠j∧aH v n∧aH j n∧whereRaw T j=whereRaw T v
theorem singleton_read (f:Fin q)(z:F0):singletonAt (compile h hb pos) f z=read h hb pos f.val (single z):=by
 let t:=pos.symm f
 have same:pos t=f:=pos.apply_symm_apply f
 rw [←same]
 unfold singletonAt
 rw [compiled_feature,test_single,read_feature]
theorem safe_center {v:F0} (iv:v∈aN 14 D) (V:OwnerView (net h hb pos hD ord) v)
  (safe:knownSafe (compile h hb pos) (aN 14 D) v) : isSafe V.weak := by
 rcases safe with root|⟨j,ij,n,vj,va,ja,eq⟩
 ·have atRoot:(net h hb pos hD ord).atWire V.site=q:=(view_where h hD hb pos ord (cl.mp iv) V).trans root
  exact ⟨V.strong (V.root atRoot),rfl⟩
 ·obtain ⟨J⟩:=hasView h hD hb pos ord (cl.mp ij)
  exact V.shared J va ja vj (((view_where h hD hb pos ord (cl.mp iv) V).trans eq.symm).trans
   (view_where h hD hb pos ord (cl.mp ij) J).symm)
include hD ord in
set_option maxHeartbeats 600000 in
theorem pair_profiles {i j n:F0}(ii:i∈aN 14 D)(jj:j∈aN 14 D)(di:i≠j)(ia:aH i n)(ja:aH j n):
  let T:=compile h hb pos
  (∃f:Fin q,singletonAt T f n=true) ∧
  (knownSafe T (aN 14 D) i→knownSafe T (aN 14 D) j →
   ∃f:Fin q,singletonAt T f n=true ∧ ∀z,shore z=shore n→singletonAt T f z=true→z=n) ∧
  (knownSafe T (aN 14 D) i → ∀k:F0,aH k n→k≠i→k≠j→
   ∃f:Fin q,singletonAt T f n=true ∧ ∃a∈({i,k}:Finset F0),∀z,
    shore z=shore n→singletonAt T f z=true→aH a z):=by
 let P:=net h hb pos hD ord
 obtain ⟨I⟩:=hasView h hD hb pos ord (cl.mp ii)
 obtain ⟨J⟩:=hasView h hD hb pos ord (cl.mp jj)
 have joint (eq:I.weak.owner=J.weak.owner):isSafe I.weak∧isSafe J.weak:=
  ⟨I.shared J ia ja di eq,J.shared I ja ia di.symm eq.symm⟩
 have align (f:Fin q)(z:F0):singletonAt (compile h hb pos) f z=P.signal f.val (single z):=
  singleton_read h hb pos f z
 refine ⟨?_,?_,?_⟩
 ·obtain ⟨k,lt,on⟩:=two_ineligible I.weak J.weak (fun eq=>⟨⟨(joint eq).1.choose⟩,⟨(joint eq).2.choose⟩⟩) ia ja di
  exact ⟨⟨k,lt⟩,(align _ n).trans on⟩
 ·intro si sj
  obtain ⟨A,_⟩:=safe_center h hD hb pos ord ii I si
  obtain ⟨B,_⟩:=safe_center h hD hb pos ord jj J sj
  obtain ⟨k,lt,on,sel⟩:=two_centers A B ia ja di
  exact ⟨⟨k,lt⟩,(align _ n).trans on,fun z side yes=>sel z side ((align _ z).symm.trans yes)⟩
 ·intro si k kn ki kj
  obtain ⟨A,atI⟩:=safe_center h hD hb pos ord ii I si
  obtain ⟨d,lt,on,allowed⟩:=mixed_centers A J.weak (fun eq=>⟨(joint (atI ▸ eq)).2.choose⟩) ia ja kn di ki kj
  refine ⟨⟨d,lt⟩,(align _ n).trans on,?_⟩
  rcases allowed with left|right
  ·exact ⟨i,by simp,fun z side yes=>left _ side ((align _ z).symm.trans yes)⟩
  ·exact ⟨k,by simp,fun z side yes=>right _ side ((align _ z).symm.trans yes)⟩
end
end Holes.Physical
namespace Selective.Five
open Finset Holes
set_option maxHeartbeats 0 in
theorem companion_geometry: ∀i n z:F0,aQ i n=true→z≠i→z≠n→
 ∃e:Fin 21,∃k:F0,aQ k n=true∧critical (ends e).1 (ends e).2 k=true ∧
  critical (ends e).1 (ends e).2 z=true ∧
  ∃u:F0,aQ i u=true∧critical (ends e).1 (ends e).2 u=true:=by decide +kernel
abbrev hitBy (v:F0)(x:X):Prop:=∃k:F0,aH v k∧x k=true
theorem second_source {P:Net}{i n:F0}(V:OwnerView P i)(hn:aH i n)(A:P.S)
  (ar:P.atWire A=P.atWire V.site)(atg:P.tag A=.inl n)(row:P.row A (aL i n))
  {k p l:F0}(kn:aH k n)(pl:aH p l)(ck:critical p l k=true)(hit:hitBy i (critical p l)) :
  ∃b:P.S,b≠A ∧ P.atWire b≤P.last ∧ P.tag b=.inl n ∧ P.row b (aL k n) ∧ P.col b (critical p l) := by
 let c:=critical p l
 obtain ⟨B,le,tag,ro,co⟩:=P.source (le_refl P.last) (P.output k n p l kn pl) (n:=n) (by
  intro z yes no;rcases Bool.or_eq_true_iff.mp yes with x|x
  ·have eq:z=k:=of_decide_eq_true x;subst z;rw [ck] at no;contradiction
  ·exact of_decide_eq_true x)
 obtain ⟨a,ia,ca⟩:=hit
 have ci:c i=false:=Bool.eq_false_iff.mpr (fun on=>(criticalFacts p l pl).1 ⟨i,a,ia,on,ca⟩)
 have vc:=V.weak.allCols c (.inl ⟨p,l,pl,rfl⟩) ci ⟨a,ia,ca⟩
 refine ⟨B,?_,le,tag,ro,co⟩
 rintro rfl
 have same:=P.unique B V.site (aL i n) c ar row co (V.weak.allRows n hn) vc
 have nt:=V.tag;rw [←same,atg] at nt
 exact bW n (Sum.inl.inj nt ▸ hn)
theorem other_quiet {P:Net}{i n:F0}(V:OwnerView P i)(ia:aH i n){A S:P.S}
  (anchor:P.atWire A=P.atWire V.site)(ta:P.tag A=.inl n)(ra:P.row A (aL i n))
  (ts:P.tag S=.inl n)(ne:A≠S)(sh:P.atWire S<P.last){z:F0}(zi:z≠i)(zn:z≠n):P.signal (P.atWire S) (single z)=false:=by
 obtain ⟨e,k,kn,ck,cz,u,iu,cu⟩:=companion_geometry i n z ((aK ..).mpr ia) zi zn
 obtain ⟨B,ba,_,tb,_,cb⟩:=second_source V ia A anchor ta ra ((aK ..).mp kn) (end_edge e) ck ⟨u,(aK ..).mp iu,cu⟩
 rcases P.two A S B n ta ts tb ne with eq|eq
 ·exact (ba eq).elim
 ·have no:=P.colOff S _ sh (eq ▸ cb)
  exact Bool.eq_false_iff.mpr (fun on=>by have yes:=P.mono _ sh z _ cz on;rw[no] at yes;contradiction)
theorem anchored_pure {P:Net}{i n:F0}(V:OwnerView P i)(ia:aH i n)(A S:P.S)
  (anchor:P.atWire A=P.atWire V.site)(tagA:P.tag A=.inl n)(onA:P.row A (aL i n))
  (tagS:P.tag S=.inl n)(sx:P.row S (single n))(sh:P.atWire S<P.last)
  (zero:∀h<P.last,P.signal h (single i)=false) :
  ∀z:F0,z≠n→P.signal (P.atWire S) (single z)=false := by
 have sn:=P.rowOn S _ sh sx
 have ne:A≠S:=by
  rintro rfl
  have off:=V.empty (anchor ▸ sh) n
  rw [←anchor,sn] at off;contradiction
 intro z zn
 by_cases zi:z=i
 ·exact zi ▸ zero _ sh
 ·exact other_quiet V ia anchor tagA onA tagS ne sh zi zn
theorem comparison_profile {P:Net}{i n:F0}(V:OwnerView P i)(ia:aH i n)
  (zero:∀h<P.last,P.signal h (single i)=false) (positive:∃h<P.last,P.signal h (single n)=true)
  (c:X)(ci:c i=true)(cn:c n=false)(compare:P.required (P.atWire V.site) (aL i n) c) :
  ∃h<P.last,P.signal h (single n)=true ∧ ∀z:F0,c z=true→P.signal h (single z)=false := by
 obtain ⟨a,le,tg,ar,ac⟩:=P.source V.bound compare (n:=n) (by
  intro z yes no;rcases Bool.or_eq_true_iff.mp yes with x|x
  ·have eq:z=i:=of_decide_eq_true x;subst z;rw [ci] at no;contradiction
  ·exact of_decide_eq_true x)
 by_cases atEnd:P.atWire a=P.atWire V.site
 ·obtain ⟨h,hh,hn⟩:=positive
  obtain ⟨s,sh,st,sr,_⟩:=P.source hh.le (P.internal h hh _ _ hn (zero h hh)) (n:=n) (by
   intro z yes _;simpa [single] using yes)
  have lim:=lt_of_le_of_lt sh hh
  have support:=anchored_pure V ia a s atEnd tg ar st sr lim zero
  exact ⟨_,lim,P.rowOn s _ lim sr,fun z cz=>support z (fun eq=> by rw [eq,cn] at cz;contradiction)⟩
 ·have earlier:P.atWire a<P.atWire V.site:=lt_of_le_of_ne le atEnd
  have lim:=lt_of_lt_of_le earlier V.bound
  have on:=(V.early _ earlier n) ▸ P.rowOn a _ lim ar
  refine ⟨_,lim,on,?_⟩
  intro z cz
  have off:=P.colOff a c lim ac
  exact Bool.eq_false_iff.mpr (fun y=>by have v:=P.mono _ lim z c cz y;rw [off] at v;contradiction)
end Selective.Five
namespace Holes.Physical
open Finset Surplus Selective Selective.Five
noncomputable section
variable {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
variable (pos:Ticket D b≃Fin q)(ord:Ordering pos)
include hD ord in
theorem root_comparison_profile {i n:F0}(ii:i∈aN 14 D)(ia:aH i n)
  (root:whereRaw (compile h hb pos) i=q)(c:Input)(negative:¬eA c)(ci:c i=true)
  (active:∃f:Fin q,singletonAt (compile h hb pos) f n=true) :
  ∃f:Fin q,singletonAt (compile h hb pos) f n=true ∧
   ∀z:F0,c z=true→singletonAt (compile h hb pos) f z=false := by
 let P:=net h hb pos hD ord
 have iv:=cl.mp ii
 obtain ⟨V⟩:=hasView h hD hb pos ord iv
 have ix:P.atWire V.site=q:=(view_where h hD hb pos ord iv V).trans root
 obtain ⟨u,ut⟩:=physicalOriginal h hD hb pos ord iv
 obtain ⟨s,co⟩:=original_cell u
 have tg:=raw_tag h hb pos iv co ut
 have eq:s=V.site:=V.unique s tg
 have last:= (root_iff h hb pos co).mp (show P.atWire s=q by rw [eq,ix])
 have compare:P.required (P.atWire V.site) (aL i n) c:=by
  rw [ix];exact protected_required h hD hb pos iv ut last ia c negative
 have zero(k:Nat)(lt:k<P.last):P.signal k (single i)=false:=by
  let f:Fin q:=⟨k,lt⟩
  let t:=pos.symm f
  have pt:(pos t).val=k:=congrArg Fin.val (pos.apply_symm_apply f)
  change read h hb pos k _=_
  rw [←pt,read_feature];exact ineligible_single h hb t iv
 obtain ⟨f,act⟩:=active
 have posf:P.signal f.val (single n)=true:=(singleton_read h hb pos f n).symm.trans act
 have cn:c n=false:=Bool.eq_false_iff.mpr (fun on=>negative ((f5 c).mpr ⟨i,n,ia,ci,on⟩))
 obtain ⟨k,lt,yes,no⟩:=comparison_profile V ia zero ⟨_,f.isLt,posf⟩ c ci cn compare
 refine ⟨⟨k,lt⟩,(singleton_read h hb pos _ _).trans yes,fun z cz=>(singleton_read h hb pos _ _).trans (no z cz)⟩
end
end Holes.Physical
namespace Selective.Five
open Finset Holes
abbrev missing (P:Net)(n:F0):Prop:=∀h<P.last,P.signal h (single n)=false
theorem anchored {P:Net}{i n:F0}(V:OwnerView P i)(adj:aH i n)(off:missing P n) :
  ∃A:P.S,P.atWire A=P.atWire V.site ∧ P.tag A=.inl n ∧ P.row A (aL i n) := by
 obtain ⟨a,le,tg,ro,_⟩:=P.source V.bound (V.comparison n adj) (n:=n) (by
  intro z yes no;rcases Bool.or_eq_true_iff.mp yes with x|x
  ·have eq:z=i:=of_decide_eq_true x;subst z;simp [single] at no
  ·exact of_decide_eq_true x)
 refine ⟨a,?_,tg,ro⟩
 by_contra ne
 have early:=lt_of_le_of_ne le ne
 have lt:=lt_of_lt_of_le early V.bound
 have pos:=(V.early _ early n) ▸ P.rowOn a _ lt ro
 rw [off _ lt] at pos;contradiction
theorem paired_geometry: ∀i n m:F0,aQ i n=true→aQ m n=true→m≠i→
 critical i n m=true ∧ ∃u:F0,aQ i u=true∧critical i n u=true:=by decide +kernel
theorem second_slot {P:Net}{i n m p l:F0}(V:OwnerView P i)(hn:aH i n)(mn:aH m n)(diff:m≠i)
  (off:missing P n)(pl:aH p l)(hi:hitBy i (critical p l))(hc:hitBy n (critical p l)) :
  ∃A B:P.S,P.atWire A=P.atWire V.site ∧ P.tag A=.inl n ∧ B≠A ∧
   P.tag B=.inl n ∧ P.atWire B≤P.last ∧ P.row B (aL m n) ∧ P.col B (critical p l) := by
 obtain ⟨A,ar,ta,ra⟩:=anchored V hn off
 obtain ⟨p1,x,ix,cx⟩:=paired_geometry i n m ((aK ..).mpr hn) ((aK ..).mpr mn) diff
 obtain ⟨B,ba,le,tb,rb,_⟩:=second_source V hn A ar ta ra mn hn p1 ⟨x,(aK ..).mp ix,cx⟩
 obtain ⟨k,nk,ck⟩:=hc
 obtain ⟨C,ca,_,tc,_,cc⟩:=second_source V hn A ar ta ra (bh nk) pl ck hi
 rcases P.two A B C n ta tb tc ba.symm with e|e
 ·exact (ca e).elim
 ·exact ⟨A,B,ar,ta,ba,tb,le,rb,e ▸ cc⟩
set_option maxHeartbeats 700000 in
theorem absent_adjacent {P:Net}{i j n m p l:F0}(I:OwnerView P i)(J:OwnerView P j)
  (ir:P.atWire I.site=P.last)(jr:P.atWire J.site=P.last)(ni:aH i n)(mj:aH j m)(nm:aH n m)
  (mi:m≠i)(nj:n≠j)(pl:aH p l)(hi:hitBy i (critical p l))(hj:hitBy j (critical p l))
  (hn:hitBy n (critical p l))(hm:hitBy m (critical p l)) :
  ¬(missing P n ∧ missing P m) := by
 rintro ⟨offN,offM⟩
 obtain ⟨a,b,ao,ta,ba,tb,bl,rb,cb⟩:=second_slot I ni (bh nm) mi offN pl hi hn
 obtain ⟨u,v,uo,tu,vu,tv,vl,rv,cv⟩:=second_slot J mj nm nj offM pl hj hm
 have comm:aL m n=aL n m:=by funext z;simp [aL,Bool.or_comm]
 rw [comm] at rb
 have notLower {x y:F0}{a b u v:P.S}(ao:P.atWire u=P.last)(tu:P.tag u=.inl y)(tv:P.tag v=.inl y)(vu:v≠u)
   (vl:P.atWire v≤P.last)(rb:P.row b (aL x y))(off:missing P x)(lt:P.atWire b<P.atWire v):False:=by
  have below:=lt_of_lt_of_le lt vl
  obtain ⟨w,ww,tw,_,_⟩:=P.source below.le (P.internal _ below _ _ (P.rowOn b _ below rb) (off _ below)) (n:=y) (by
   intro z yes no;rcases Bool.or_eq_true_iff.mp yes with k|k
   ·have eq:z=x:=of_decide_eq_true k;subst z;simp [single] at no
   ·exact of_decide_eq_true k)
  rcases P.two u v w y tu tv tw vu.symm with eq|eq
  ·rw [eq,ao] at ww;omega
  ·rw [eq] at ww;omega
 have same:P.atWire b=P.atWire v:=by
  rcases lt_trichotomy (P.atWire b) (P.atWire v) with lt|eq|gt
  ·exact (notLower (a:=a) (uo.trans jr) tu tv vu vl rb offN lt).elim
  ·exact eq
  ·rw [←comm] at rv
   exact (notLower (a:=u) (ao.trans ir) ta tb ba bl rv offM gt).elim
 have bs:=P.unique b v (aL n m) (critical p l) same rb cb rv cv
 rw [bs,tv] at tb
 exact bW n (Sum.inl.inj tb ▸ nm)
end Selective.Five
namespace Holes.Physical
section
open Finset Surplus Selective Selective.Five
abbrev Sign:=Fin 4→F0→Bool
abbrev active (s:Sign)(n:F0):=∃f,s f n=true
structure ZeroModel (I:Finset F0)(s:Sign):Prop where
 marked:∀i∈I,¬active s i
 common:∀i∈I,∀j∈I,∀n,i≠j→aH i n→aH j n→
  ∃f,s f n=true ∧ ∀z,shore z=shore n→s f z=true→z=n
 separate:∀i∈I,∀n,aH i n→active s n→∀c:Input,¬eA c→c i=true→
  ∃f,s f n=true ∧ ∀z,c z=true→s f z=false
 cover:∀i∈I,∀j∈I,∀n m p l:F0,aH i n→aH j m→aH n m→m≠i→n≠j→aH p l→
  hitBy i (critical p l)→hitBy j (critical p l)→hitBy n (critical p l)→hitBy m (critical p l)→
  active s n∨active s m
noncomputable section
theorem actualZero {D:aJ} (h:a9 14 D) (hD:be D) {b:F0→Nat} (hb:dz 14 D b)
  (pos:Ticket D b≃Fin 4) (ord:Ordering pos)(zero:bu 14 D=0):
  ZeroModel (aN 14 D) (singletonAt (compile h hb pos)) := by
 classical
 let P:=net h hb pos hD ord
 have last {i:F0}(V:OwnerView P i):P.atWire V.site=P.last:=by
  by_contra ne
  have lt:=lt_of_le_of_ne V.bound ne
  have inc:P.atWire V.site∈emptySet P:=mem_filter.mpr ⟨mem_range.mpr lt,V.empty lt⟩
  have card:(emptySet P).card=0:=(countEmpty h hb pos hD ord).trans zero
  simpa [card_eq_zero.mp card] using inc
 have root {i:F0}(ii:i∈aN 14 D):whereRaw (compile h hb pos) i=4:=by
  obtain ⟨v⟩:=hasView h hD hb pos ord (cl.mp ii)
  exact (view_where h hD hb pos ord (cl.mp ii) v).symm.trans (last v)
 refine ⟨?_,?_,?_,?_⟩
 ·rintro i ii ⟨f,hf⟩
  let t:=pos.symm f
  have pt:pos t=f:=pos.apply_symm_apply f
  rw [singleton_read,←pt,read_feature] at hf
  rw [ineligible_single h hb t (cl.mp ii)] at hf
  contradiction
 ·intro i ii j jj n ij ni nj
  exact (pair_profiles h hD hb pos ord ii jj ij ni nj).2.1 (.inl (root ii)) (.inl (root jj))
 ·intro i ii n ni act c neg ci
  exact root_comparison_profile h hD hb pos ord ii ni (root ii) c neg ci act
 ·intro i ii j jj n m p l ni jm nm mi nj pl hi hj hn hm
  obtain ⟨I⟩:=hasView h hD hb pos ord (cl.mp ii)
  obtain ⟨J⟩:=hasView h hD hb pos ord (cl.mp jj)
  have none {z:F0}(no:¬active (singletonAt (compile h hb pos)) z):missing P z:=by
   intro k lt
   exact Bool.eq_false_iff.mpr (fun yes=>no ⟨⟨k,lt⟩,(singleton_read h hb pos _ _).trans yes⟩)
  by_contra bad
  exact absent_adjacent I J (last I) (last J) ni jm nm mi nj pl hi hj hn hm
   ⟨none (fun a=>bad (.inl a)),none (fun a=>bad (.inr a))⟩
end
end
namespace ZeroCheck
section
open Finset Selective Selective.Five
structure Rq where
 k:Fin 10
 kind:Nat
 i:F0
 a:Nat
 deriving Inhabited,DecidableEq
def family (w:Bool):Finset F0:=if w then ({0,1,2,11}:Finset F0) else ({0,1,11,12}:Finset F0)
def vertices (w:Bool):List F0:=if w then [3,4,5,6,7,8,9,10,12,13] else [2,3,4,5,6,7,8,9,10,13]
def vertex (w:Bool)(k:Fin 10):F0:=(vertices w).getD k.val 0
def no (w:Bool)(d:Rq)(z:F0):Bool:=
 if d.kind=0 then false else if d.kind=1 then shore z==shore (vertex w d.k) && z != vertex w d.k
 else d.a.testBit z.val
local instance (i j:F0):Decidable (aH i j):=decidable_of_iff _ (aK i j)
local instance (i:F0)(c:Input):Decidable (hitBy i c):=by unfold hitBy;infer_instance
local instance (c:Input):Decidable (eA c):=by unfold eA;infer_instance
def valid (w:Bool)(d:Rq):Prop:=
 let n:=vertex w d.k
 if d.kind=0 then True else if d.kind=1 then
  let j:F0:=Fin.ofNat 14 d.a
  d.i∈family w∧j∈family w∧d.i≠j∧aH d.i n∧aH j n
 else d.i∈family w∧aH d.i n ∧ ¬eA (fun z=>d.a.testBit z.val)∧d.a.testBit d.i.val=true
instance (w)(d):Decidable (valid w d):=by
 unfold valid
 dsimp only
 split
 ·infer_instance
 ·split <;> infer_instance
end
section
open Finset Selective Selective.Five
def encode {n:Nat}(a:Fin n→Bool):BitVec (List.ofFn a).length:=BitVec.ofBoolListLE (List.ofFn a)
theorem encode_bit {n:Nat}(a:Fin n→Bool)(i:Fin n):(encode a).toNat.testBit i.val=a i:=by
 rw [BitVec.testBit_toNat,encode,BitVec.getLsbD_ofBoolListLE]
 simp [List.getD_eq_getElem?_getD,i.isLt]
theorem encode_bound {n:Nat}(a:Fin n→Bool):(encode a).toNat<2^n:=by
 simpa using (encode a).isLt
def united (w:Bool)(s:Sign)(k:Fin 10):Bool:=(List.finRange 4).any (fun f=>s f (vertex w k))
theorem united_on (w:Bool)(s:Sign)(k:Fin 10):united w s k=true↔active s (vertex w k):=by
 simp [united,active,List.any_eq_true]
def total (w:Bool)(s:Sign):Nat:=(encode (united w s)).toNat
theorem total_on (w:Bool)(s:Sign)(k:Fin 10):(total w s).testBit k.val=true↔active s (vertex w k):=by
 rw [total,encode_bit,united_on]
def meets (w:Bool)(s:Sign)(d:Rq)(f:Fin 4):Prop:=
 s f (vertex w d.k)=true ∧ ∀z:F0,no w d z=true→s f z=false
theorem disjoint_meets {w:Bool}{s:Sign}{a b:Rq}{f g:Fin 4}
  (aa:meets w s a f)(bb:meets w s b g)
  (clash:(no w a (vertex w b.k) || no w b (vertex w a.k))=true):f≠g:=by
 rintro rfl
 rcases Bool.or_eq_true_iff.mp clash with ab|ba
 ·have off:=aa.2 _ ab;rw[bb.1] at off;contradiction
 ·have off:=bb.2 _ ba;rw[aa.1] at off;contradiction
end
section
open Finset Selective Selective.Five Surplus
def rawUnion (w:Bool)(u:Nat)(v:F0):Bool:=
 (List.finRange 10).any (fun k=>vertex w k==v && u.testBit k.val)
end
section
open Finset Surplus
noncomputable section
open Finset Selective Selective.Five Surplus
local instance (i j:F0):Decidable (aH i j):=decidable_of_iff _ (aK i j)
local instance (i:F0)(c:Input):Decidable (hitBy i c):=by unfold hitBy;infer_instance
local instance (c:Input):Decidable (eA c):=by unfold eA;infer_instance
def sec (j:Fin 3):F0:=([7,8,13]:List F0).getD j.val 0
def freeP:S0:={3,4,6}
def freeL:S0:={9,10,12}
set_option maxHeartbeats 0 in
theorem crossProfile {s:Sign}(M:ZeroModel (family true) s){p l:F0}
  (link:(p,l)∈([(3,12),(4,10),(6,9)]:List (F0×F0))):active s p∨active s l:=by
 have G:∀p l:F0,(p,l)∈([(3,12),(4,10),(6,9)]:List (F0×F0)) →
   ∃i∈family true,∃j∈family true,∃e:Fin 21,let c:=critical (ends e).1 (ends e).2
    aH i p∧aH j l∧aH p l∧l≠i∧p≠j∧hitBy i c∧hitBy j c∧hitBy p c∧hitBy l c:=by decide +kernel
 obtain ⟨i,ii,j,jj,e,ip,jl,pl,li,pj,ci,cj,cp,cl⟩:=G p l link
 exact M.cover i ii j jj p l _ _ ip jl pl li pj (end_edge e) ci cj cp cl
set_option maxHeartbeats 0 in
theorem threeProfilePlus {s:Sign}(M:ZeroModel (family true) s):
  (∀v∈freeL,¬active s v) ∧ ∀f:Fin 4,s f 5=false:=by
 classical
 have common:∀j:Fin 3,∃i∈family true,∃k∈family true,i≠k ∧ aH i (sec j) ∧ aH k (sec j):=by decide +kernel
 have avail (j:Fin 3):∃h:Fin 4,s h (sec j)=true ∧ ∀n:F0,shore n=shore (sec j) → s h n=true → n=sec j:=by
  obtain ⟨i,ii,k,kk,ik,in',kn⟩:=common j
  exact M.common i ii k kk _ ik in' kn
 choose f on pure using avail
 have side:∀i j,shore (sec i)=shore (sec j):=by decide
 have unique:Function.Injective f:=by
  intro i j eq
  have same:=pure j (sec i) (side i j) (eq ▸ on i)
  exact (by decide +kernel: Function.Injective sec) same
 have four:∀f:Fin 3→Fin 4,Function.Injective f → ∃d:Fin 4,∀k:Fin 4,k=d ∨ ∃j,k=f j:=by decide +kernel
 obtain ⟨d,all⟩:=four f unique
 have key {k:Fin 4}{l:F0}(ll:l∈freeL)(yes:s k l=true):k=d:=by
  rcases all k with eq|⟨j,rfl⟩
  ·exact eq
  have G:∀l∈freeL,∀j,shore l=shore (sec j) ∧ l≠sec j:=by decide
  exact ((G l ll j).2 (pure j _ (G l ll j).1 yes)).elim
 have anyP:∃p∈freeP,active s p:=by
  by_contra! absent
  have harvest {p l:F0}(pair:(p,l)∈([(3,12),(4,10),(6,9)]:List (F0×F0)))(p0:p∈freeP)(l0:l∈freeL):s d l=true:=by
   obtain ⟨k,on⟩:active s l:=(crossProfile M pair).resolve_left (fun ⟨f,yes⟩=>absent p p0 f yes)
   exact key l0 on ▸ on
  have ten:=harvest (p:=4) (l:=10) (by decide) (by decide) (by decide)
  have nine:=harvest (p:=6) (l:=9) (by decide) (by decide) (by decide)
  obtain ⟨k,yes,no⟩:=M.separate 1 (by decide) 9 (by decide) ⟨d,nine⟩ (aL 1 10) (by decide +kernel) (by decide)
  have off:=no 10 (by decide);rw[key (by decide) yes,ten] at off;contradiction
 obtain ⟨p,p0,activeP⟩:=anyP
 let lines:Input:=fun z=>decide (7≤z.val)
 have adj:∀p∈freeP,aH 11 p:=by decide
 obtain ⟨k,_,quiet⟩:=M.separate 11 (by decide) p (adj p p0) activeP lines (by decide +kernel) (by decide)
 have kd:k=d:=by
  rcases all k with eq|⟨j,rfl⟩
  ·exact eq
  have high:∀j,lines (sec j)=true:=by decide
  have no:=quiet _ (high j);rw[on] at no;contradiction
 have outside:∀v∈freeL,¬active s v:=by
  rintro v hv ⟨j,yes⟩
  have hi:∀v∈freeL,lines v=true:=by decide
  have off:=quiet _ (hi v hv);rw[kd,←key hv yes,yes] at off;contradiction
 have sole {j:Fin 3}{w:Fin 4}(yes:s w (sec j)=true):w=f j:=by
  rcases all w with eq|⟨t,rfl⟩
  ·have hi:∀j,lines (sec j)=true:=by decide
   have no:=quiet _ (hi j);rw[kd,←eq,yes] at no;contradiction
  ·exact congrArg f ((by decide +kernel:Function.Injective sec) (pure t _ (side j t) yes)).symm
 let pts:Input:=fun z=>decide (z.val<7)
 have pointFree (j:Fin 3):∀p,pts p=true→s (f j) p=false:=by
  obtain ⟨i,ii,_,_,_,adj,_⟩:=common j
  have lo:pts i=true:=by
   have G:∀i∈family true,∀j,aH i (sec j)→pts i=true:=by decide +kernel
   exact G i ii j adj
  obtain ⟨w,yes,no⟩:=M.separate i ii (sec j) adj ⟨f j,on j⟩ pts (by decide +kernel) lo
  exact sole yes ▸ no
 obtain ⟨w,w3,no⟩:=M.separate 11 (by decide) 3 (by decide) ((crossProfile M (p:=3) (l:=12) (by decide)).resolve_right (outside 12 (by decide)))
   (aL 11 5) (by decide +kernel) (by decide)
 have wd:w=d:=by
  rcases all w with eq|⟨j,rfl⟩
  ·exact eq
  ·have off:=pointFree j 3 (by decide);rw[w3] at off;contradiction
 refine ⟨outside,fun k=>?_⟩
 rcases all k with eq|⟨j,rfl⟩
 ·exact eq.symm ▸ wd ▸ no 5 (by decide)
 ·exact pointFree j 5 (by decide)
def arm (j:Fin 3):F0:=([9,10,12]:List F0).getD j.val 0
def peg (j:Fin 3):F0:=([1,0,2]:List F0).getD j.val 0
def tip (j:Fin 3):F0:=([6,4,3]:List F0).getD j.val 0
set_option maxHeartbeats 0 in
theorem twoArms {P:Net}(views:∀j:Fin 3,j.val<2→Nonempty (OwnerView P (peg j)))
  (off:∀j:Fin 3,j.val<2→missing P (arm j))(rows:∀j:Fin 3,j.val<2 → ∀h<P.last,P.signal h (aL 5 (arm j))=false):False:=by
 have G:∀j,aH 5 (arm j) ∧ aH (tip j) 11 ∧ aH (peg j) (arm j) ∧ (5:F0)≠peg j ∧ (5:F0)≠arm j ∧
   (∀z,aL 5 (arm j) z=true→critical (tip j) 11 z=false→z=5) ∧
   ∀k,k≠j→hitBy (peg k) (critical (tip j) 11) ∧ hitBy (arm k) (critical (tip j) 11):=by decide +kernel
 have raw (j:Fin 3):∃A:P.S,P.atWire A≤P.last ∧ P.tag A=.inl 5 ∧ P.row A (aL 5 (arm j)) ∧ P.col A (critical (tip j) 11):=
  P.source (le_refl P.last) (P.output _ _ _ _ (G j).1 (G j).2.1) (G j).2.2.2.2.2.1
 choose A leA tag row col using raw
 have root {B:P.S}{j:Fin 3}(small:j.val<2)(le:P.atWire B≤P.last)(r:P.row B (aL 5 (arm j))):P.atWire B=P.last:=by
  by_contra ne
  have lt:=lt_of_le_of_ne le ne
  have yes:=P.rowOn _ _ lt r;rw[rows j small _ lt] at yes;contradiction
 have sep (j k:Fin 3)(ne:k≠j)(small:k.val<2):A j≠A k:=by
  intro eq
  obtain ⟨I⟩:=views k small
  obtain ⟨hi,hc⟩:=(G j).2.2.2.2.2.2 k ne
  obtain ⟨_,B,_,_,_,tb,le,rb,cb⟩:=second_slot I (G k).2.2.1 (G k).1 (G k).2.2.2.1 (off k small) (G j).2.1 hi hc
  have ra:=eq.symm ▸ row k
  have ab:=P.unique (A j) B _ _ ((root small (leA j) ra).trans (root small le rb).symm) ra (col j) rb cb
  exact (G k).2.2.2.2.1 (Sum.inl.inj ((tag j).symm.trans (ab ▸ tb)))
 rcases P.two (A 0) (A 1) (A 2) 5 (tag 0) (tag 1) (tag 2) (sep 0 1 (by decide) (by decide)) with eq|eq
 ·exact sep 2 0 (by decide) (by decide) eq
 ·exact sep 2 1 (by decide) (by decide) eq
set_option maxHeartbeats 0 in
theorem commonZeroAt {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b)(pos:Ticket D b≃Fin 4)(ord:Ordering pos)
  (mark:∀j:Fin 3,j.val<2→peg j∈aN 14 D)(zero:bu 14 D=0)
  (off:∀j:Fin 3,j.val<2→¬active (singletonAt (compile h hb pos)) (arm j))
  (five:∀f:Fin 4,singletonAt (compile h hb pos) f 5=false):False:=by
 let P:=net h hb pos hD ord
 have M:=actualZero h hD hb pos ord zero
 have live {k:Nat}(lt:k<P.last)(no:∀v,P.signal k (single v)=false):False:=by
  have mem:k∈emptySet P:=mem_filter.mpr ⟨mem_range.mpr lt,no⟩
  have eq:(emptySet P).card=0:=(countEmpty h hb pos hD ord).trans zero
  simpa [card_eq_zero.mp eq] using mem
 have missingOf {v:F0}(off:¬active (singletonAt (compile h hb pos)) v):missing P v:=
  fun k hk=>(singleton_read h hb pos ⟨k,hk⟩ v).symm.trans (Bool.eq_false_iff.mpr (fun on=>off ⟨_,on⟩))
 have view (j:Fin 3)(js:j.val<2):Nonempty (OwnerView P (peg j)):=hasView h hD hb pos ord (cl.mp (mark j js))
 apply twoArms view (fun j js=>missingOf (off j js))
 intro j js k hk
 apply Bool.eq_false_iff.mpr;intro yes
 have no: P.signal k (single 5)=false:=(singleton_read h hb pos ⟨k,hk⟩ 5).symm.trans (five _)
 have only:∀j:Fin 3,∀v,aL 5 (arm j) v=true→single 5 v=false→v=arm j:=by decide
 obtain ⟨S,le,ts,_,_⟩:=P.source hk.le (P.internal k hk _ _ yes no) (only j)
 have sh:=lt_of_le_of_lt le hk
 obtain ⟨V⟩:=view j js
 have adj:∀j,aH (peg j) (arm j):=by decide
 obtain ⟨A,ar,ta,ra⟩:=anchored V (adj j) (missingOf (off j js))
 have ne:A≠S:=by
  intro eq
  have lo:P.atWire V.site<P.last:=ar ▸ eq ▸ sh
  exact live lo (V.empty lo)
 apply live sh
 intro z;by_cases zi:z=peg j
 ·exact zi ▸ missingOf (M.marked _ (mark j js)) _ sh
 by_cases zn:z=arm j
 ·exact zn ▸ missingOf (off j js) _ sh
 exact other_quiet V (adj j) ar ta ra ts ne sh zi zn
def beam (j:Fin 4):F0:=([7,8,12,13]:List F0).getD j.val 0
set_option maxHeartbeats 0 in
theorem fourProfilePlus {s:Sign}(M:ZeroModel ({0,1,2,3}:S0) s):
  (∀j:Fin 3,j.val<2→¬active s (arm j)) ∧ ∀f:Fin 4,s f 5=false:=by
 classical
 let points:Input:=fun z=>decide (z.val<7)
 have bag:∀j:Fin 4,∃i∈({0,1,2,3}:S0),∃k∈({0,1,2,3}:S0),i≠k ∧ points i=true ∧ aH i (beam j) ∧ aH k (beam j):=by decide +kernel
 have src (j:Fin 4):∃f:Fin 4,s f (beam j)=true ∧ ∀n:F0,shore n=shore (beam j)→s f n=true→n=beam j:=by
  obtain ⟨i,ii,k,kk,d,_,x,y⟩:=bag j
  exact M.common i ii k kk _ d x y
 choose f on pure using src
 have side:∀j k,shore (beam j)=shore (beam k):=by decide
 have binj:Function.Injective beam:=by decide +kernel
 have inj:Function.Injective f:=fun i j eq=>binj (pure j _ (side i j) (eq ▸ on i))
 have surj:Function.Surjective f:=(Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩ |>.2
 constructor
 ·rintro j js ⟨v,yes⟩
  obtain ⟨k,rfl⟩:=surj v
  have G:∀j:Fin 3,j.val<2→∀k,shore (arm j)=shore (beam k) ∧ arm j≠beam k:=by decide
  exact (G j js k).2 (pure k _ (G j js k).1 yes)
 ·intro w;obtain ⟨j,rfl⟩:=surj w
  obtain ⟨i,ii,_,_,_,pi,ij,_⟩:=bag j
  obtain ⟨k,yes,no⟩:=M.separate i ii (beam j) ij ⟨f j,on j⟩ points (by decide +kernel) pi
  obtain ⟨v,rfl⟩:=surj k
  have vj:=binj (pure v _ (side j v) yes)
  exact vj.symm ▸ no 5 (by decide)
theorem starClose {I:S0}(count:I.card=4)(mark:∀j:Fin 3,j.val<2→peg j∈I)
  (prof:∀{s:Sign},ZeroModel I s→(∀j:Fin 3,j.val<2→¬active s (arm j)) ∧ ∀f:Fin 4,s f 5=false)
  {D:aJ}(h:a9 14 D)(hD:be D)(size:D.length=27)(id:aN 14 D=I)(zero:bu 14 D=0):False:=by
 obtain ⟨b,hb⟩:=dB bn h.1 (bl hD)
 obtain ⟨p,o⟩:=ordered_features h size hb
 let pos:=p.trans (finCongr (id ▸ count:(aN 14 D).card=4))
 have ord:Ordering pos:=fun u v=>o u v
 have M:=actualZero h hD hb pos ord zero;rw[id] at M
 obtain ⟨off,five⟩:=prof M
 exact commonZeroAt h hD hb pos ord (id ▸ mark) zero off five
theorem closedThreeOneZero {D:aJ}(h:a9 14 D)(hD:be D)(size:D.length=27)(id:aN 14 D=family true)(zero:bu 14 D=0):False:=by
 apply starClose (I:=family true) (by decide) (by decide) _ h hD size id zero
 intro s M;obtain ⟨off,five⟩:=threeProfilePlus M
 exact ⟨fun j _=>off _ ((by decide:∀j,arm j∈freeL) j),five⟩
theorem linePlusOneClosed {D:aJ}(h:a9 14 D)(hD:be D)(size:D.length=27)(id:aN 14 D=({0,1,2,3}:S0)):False:=
 starClose (I:={0,1,2,3}) (by decide) (by decide) fourProfilePlus h hD size id (Selective.Five.four_zero h hD size id)
end
end
end ZeroCheck
end Holes.Physical
end Fano
end
section
namespace Fano.Holes
namespace Physical
section
open Finset Surplus Selective Selective.Five
noncomputable section
variable {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
variable (pos:Ticket D b≃Fin q)(ord:Ordering pos)
include hD ord in
theorem shared_comparison_profile {i j n:F0}(ii:i∈aN 14 D)(jj:j∈aN 14 D)(ia:aH i n)
  (same:whereRaw (compile h hb pos) i=whereRaw (compile h hb pos) j)
  (c:Input)(negative:¬eA c)(ci:c i=true)(hit:∃k:F0,aH j k∧c k=true)
  (active:∃f:Fin q,singletonAt (compile h hb pos) f n=true):
  ∃f:Fin q,singletonAt (compile h hb pos) f n=true ∧
   ∀z:F0,c z=true→singletonAt (compile h hb pos) f z=false:=by
 by_cases root:whereRaw (compile h hb pos) i=q
 ·exact root_comparison_profile h hD hb pos ord ii ia root c negative ci active
 let P:=net h hb pos hD ord
 obtain ⟨V⟩:=hasView h hD hb pos ord (cl.mp ii)
 obtain ⟨J⟩:=hasView h hD hb pos ord (cl.mp jj)
 have wi:=view_where h hD hb pos ord (cl.mp ii) V
 have wj:=view_where h hD hb pos ord (cl.mp jj) J
 have less:P.atWire V.site<P.last:=lt_of_le_of_ne V.bound (fun eq=>root (wi.symm.trans eq))
 have site:P.atWire V.site=P.atWire J.site:=(wi.trans same).trans wj.symm
 obtain ⟨u,ut⟩:=physicalOriginal h hD hb pos ord (cl.mp jj)
 obtain ⟨s,co⟩:=original_cell u
 have tg:=raw_tag h hb pos (cl.mp jj) co ut
 have se:s=J.site:=J.unique s tg
 have before:u.1.val<D.length:=by
  have bound:=u.1.isLt
  have ne:u.1.val≠D.length:=fun eq=>by
   have qq:P.atWire s=q:=(root_iff h hb pos co).mpr eq
   rw [se,←site] at qq
   exact (ne_of_lt less) qq
  omega
 have negative':¬cN HG c:=fun yes=>negative ((f5 c).mpr yes)
 have off:P.signal (P.atWire V.site) c=false:=by
  rw [site,←se]
  exact (internal_value h hb pos co before _).trans
   ((slot_internal_values h hD hb (cl.mp jj) before ut).2.2 c negative' hit)
 have req:=P.internal _ less _ _ (P.rowOn V.site _ less (V.weak.allRows n ia)) off
 have zero(k:Nat)(lt:k<P.last):P.signal k (single i)=false:=by
  let f:Fin q:=⟨k,lt⟩
  let t:=pos.symm f
  have pt:(pos t).val=k:=congrArg Fin.val (pos.apply_symm_apply f)
  change read h hb pos k _=_
  rw [←pt,read_feature];exact ineligible_single h hb t (cl.mp ii)
 obtain ⟨f,act⟩:=active
 have posf:P.signal f.val (single n)=true:=(singleton_read h hb pos f n).symm.trans act
 have cn:c n=false:=Bool.eq_false_iff.mpr (fun on=>negative ((f5 c).mpr ⟨i,n,ia,ci,on⟩))
 obtain ⟨k,lt,yes,no⟩:=comparison_profile V ia zero ⟨_,f.isLt,posf⟩ c ci cn req
 exact ⟨⟨k,lt⟩,(singleton_read h hb pos _ _).trans yes,fun z cz=>(singleton_read h hb pos _ _).trans (no z cz)⟩
end
end
namespace ZeroCheck
open Finset Surplus Selective Selective.Five
def hub (i:F0):F0:=if i.val<7 then 7 else 3
def coHub (i:F0):F0:=if i.val<7 then 3 else 7
def maskCut (i:F0)(z:F0):Bool:=((if i=0 then 8713 else if i=1 then 1290 else if i=11 then 2212 else 4304):Nat).testBit z.val
set_option maxHeartbeats 0 in
theorem corners: ∀i∈family false,aH i (hub i)∧maskCut i i=true∧maskCut i (coHub i)=true ∧
 (∀u v:F0,aQ u v=true→maskCut i u=true→maskCut i v=false) ∧
 ∀j∈family false,j≠i→∃u:F0,aQ j u=true∧maskCut i u=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem atMostTwoEmpty {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b)(pos:Ticket D b≃Fin 4)(ord:Ordering pos)
  (id:aN 14 D=family false)(V:Valid (family false) (bu 14 D) (compile h hb pos)):bu 14 D≤2:=by
 classical
 let T:=compile h hb pos;let s:=singletonAt T
 let B:=univ.filter (fun f:Fin 4=>∀z:F0,s f z=false)
 let H:=univ\B
 have cardB:B.card=bu 14 D:=V.emptyCount
 have budget:H.card+B.card=4:=by simpa [H] using card_sdiff_add_card_eq_card (show B⊆univ from subset_univ _)
 have member {f:Fin 4}{z:F0}(on:s f z=true):f∈H:=by
  apply mem_sdiff.mpr;refine ⟨mem_univ _,?_⟩
  intro inc;have no:=(mem_filter.mp inc).2 z;rw [on] at no;cases no
 have mk (i j n:F0)(a:i∈family false)(b:j∈family false)(ij:i≠j)(inn:aH i n)(jnn:aH j n):active s n:=
  (pair_profiles h hD hb pos ord (id ▸ a) (id ▸ b) ij inn jnn).1
 have o3:active s 3:=mk 11 12 3 (by decide) (by decide) (by decide) (by decide) (by decide)
 have o7:active s 7:=mk 0 1 7 (by decide) (by decide) (by decide) (by decide) (by decide)
 have on (i:F0):active s (hub i) ∧ active s (coHub i):=by unfold hub coHub;split <;> simp_all
 by_contra gt
 have small:H.card≤1:=by omega
 have no {i:F0}(iv:i∈family false)(fire:∃f:Fin 4,s f (hub i)=true ∧ ∀z:F0,maskCut i z=true→s f z=false):False:=by
  obtain ⟨f,fn,rest⟩:=fire
  obtain ⟨g,gm⟩:=(on i).2
  have eq:f=g:=card_le_one.mp small f (member fn) g (member gm)
  have contradiction':=rest _ (corners i iv).2.2.1
  rw [eq,gm] at contradiction';cases contradiction'
 let O (i:F0):Fin 5:=T.host (Fin.castAdd 4 i,0)
 have crit {i:F0}(iv:i∈family false):¬eA (maskCut i):=by
  rintro yes;obtain ⟨u,v,edge,cu,cv⟩:=(f5 _).mp yes
  have bad:=(corners i iv).2.2.2.1 u v ((aK ..).mpr edge) cu
  rw [cv] at bad;cases bad
 have inn (i:F0)(iv:i∈family false):(O i).val<4:=by
  have cap:=(O i).isLt
  by_contra ne
  have eq:whereRaw T i=4:=by change (O i).val=4;omega
  have geom:=corners i iv
  exact no iv (root_comparison_profile h hD hb pos ord (id ▸ iv) geom.1 eq _ (crit iv) geom.2.1 (on i).1)
 have different (i j:F0)(iv:i∈family false)(jv:j∈family false)(same:O i=O j):i=j:=by
  by_contra ij
  have geom:=corners i iv
  obtain ⟨u,ju,cu⟩:=geom.2.2.2.2 j jv (Ne.symm ij)
  exact no iv (shared_comparison_profile h hD hb pos ord (id ▸ iv) (id ▸ jv) geom.1
   (congrArg Fin.val same) _ (crit iv) geom.2.1 ⟨u,(aK ..).mp ju,cu⟩ (on i).1)
 let site (i:F0):Fin 4:=⟨(O i).val % 4,Nat.mod_lt _ (by decide)⟩
 have link {i:F0}(iv:i∈family false):(site i).castSucc=O i:=Fin.ext (Nat.mod_eq_of_lt (inn i iv))
 have inj:Set.InjOn site (family false):=by
  intro i iv j jv eq
  exact different i j iv jv ((link iv).symm.trans ((congrArg Fin.castSucc eq).trans (link jv)))
 have sub:(family false).image site⊆B:=by
  intro a inc;obtain ⟨i,iv,rfl⟩:=mem_image.mp inc
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro z;change T.value (site i).castSucc (singletonTest z)=false
  rw [link iv];exact (V.located i iv).2.2.2.2 z
 have bound:=card_le_card sub
 rw [card_image_of_injOn inj] at bound
 have four:(family false).card=4:=by decide
 obtain ⟨f,yes⟩:=o3
 have posCard:H.Nonempty:=⟨f,member yes⟩
 have positive:=card_pos.mpr posCard
 omega
end ZeroCheck
namespace Positive22
section
open Finset Selective Selective.Five ZeroCheck
abbrev Seat:=F0→Fin 5
def centers:List F0:=[0,1,11,12]
def seat (a b c d:Fin 5)(z:F0):Fin 5:=if z=0 then a else if z=1 then b else if z=11 then c else d
def occupied (o:Seat):Nat:=((centers.map o).toFinset.erase 4).card
def safe (o:Seat)(v:F0):Bool:=o v==4 || centers.any (fun j=>j != v && shore j==shore v && o j==o v)
def seatKey (o:Seat):Nat:=
 let mark (v:F0):=if o v=4 then 0 else 1+centers.findIdx (fun i=>o i==o v)
 mark 0+5*mark 1+25*mark 11+125*mark 12
def packedRecord (i:Nat):Nat:=(0xd113869d04e869c01fc69d1428690000009e81a428e087428c01fc28e8824280000008d113867d04e867c01fc67d1428670000007e81a426e087426c01fc26e8824260000006d113865d04e865c01fc65d142865e81a425e087425c01fc25e882425000041500000053fe02e4ba682e4b3a12e4b2292e400000043fe03237d3032374e4323743432300000033fe02e2ba682e2b3a12e2b2292e200000023fe03217d3032174e432174343213fe02e1ba682e1b3a12e1b2292e100032d100000013fe03207d3032074e432074343200000000:Nat) >>> (28*i)
def groupWord (i:Nat):Nat:=((0x29200000b8500002d30000088000000f0400009c0000e60140028609000d4800002b3cc000a941c002564b000bcf2c0039509000bc800002364d0007870c0031805000ca728002a905000de028002898e000b6028001e70b0007912c00329cd000b623000378cd000a242400359c5000ba828002da4a000ba930002140000084f0400271810008900409901820266d5180856446039a5f380be97ca036c5f340e357ca0236c6100a264cc037818240b602040329db340da764d0398d41c0be220002a98f2c099644603aa5f2408da5c60257060c0eb37cb021486040beb7cb035c1f1c0b604cc0329c8100de074d028996240ea348c03181b340ee364d03088f300d6720002c994240ba97ca0214060798dc5c6aa65921bab1f609be24460b0adf4ccd717c813bd9f5c9eaa7d233bd9f74dd276c60f5c5f6cbe637460fbcdf4cbaa47171af898406baa7c80aa990182:Nat) >>> (30*i))%1073741824
def forbiddenWord (i:Nat):Nat:=((0x9102430909241489122308542144848211481806601940630181056014504440d803440c903100850130:Nat) >>> (14*i))%16384
def domains:List Nat:=[252,476,492,748,760,1212,1272,1452,1496,1960,1992,8380,8412,8876,8920,9100,9160,9612,9624,9880,9896,10120]
def positions:List (Nat×Nat):=[(0,0),(1,156),(1,310),(1,151),(1,131),(1,31),(1,450),(1,260),(1,60),(1,126),(1,26),(1,6),(1,500),(1,75),(1,10),(1,1),(1,0),(2,156),(2,531),(2,206),(2,456),(2,161),(2,286),(2,186),(2,311),(2,310),(2,560),(2,335),(2,460),(2,151),(2,526),(2,201),(2,451),(2,131),(2,506),(2,136),(2,261),(2,31),(2,81),(2,36),(2,61),(2,450),(2,575),(2,260),(2,510),(2,60),(2,85),(2,126),(2,501),(2,26),(2,76),(2,6),(2,11),(2,500),(2,75),(2,10),(2,1),(2,0)]
def chooseGroup (e code:Nat):Nat:=
 match e,code with
 | 0,0=>0x244889110105040a084851c008060c08583001c181023068f
 | 1,156 | 1,310 | 1,151 | 1,131 | 1,31 | 1,450 | 1,260 | 1,60 | 1,126 | 1,26 | 1,6 | 1,0=>0x72e5ab52c60a142c54b162660b172a54a1328509972654a93
 | 1,500=>0x74e9c385c9ca144c9d1a3268d39d3a74a1328509a626c1313
 | 1,75=>0x72e5bb72c810202c54b166294b282a557a84aa0f1e3c54aa5
 | 1,10=>0x74e9ab534ad59f3470d1a567cd2238715223eb512a5470e32
 | 1,1=>0x76edb365290d9b429162132b19a95290d99366cca132b1a19
 | 2,156 | 2,456 | 2,286 | 2,186 | 2,310 | 2,151 | 2,131 | 2,31 | 2,450 | 2,260 | 2,60 | 2,126 | 2,26 | 2,6 | 2,0=>0xaf5ea5478f1e3c7cf9ebd7af5f3c78f1e3c78f1ebd7af5fbd
 | 2,531 | 2,560 | 2,526 | 2,506 | 2,500=>0xb162a5478f1e3c870debd7af62bc78f1e3c78f1ebd7af61bd
 | 2,206 | 2,335 | 2,201 | 2,81 | 2,75=>0xaf5ea5478f1e3c7cf9f3e7cf9f3c78f1e3c78f1fbf7efdfc4
 | 2,161 | 2,460 | 2,136 | 2,36 | 2,10=>0xaf5ead57cf9f3e7cf9f3e7cf9f3f7efdfc28309fbf7efdfc1
 | 2,311 | 2,451 | 2,261 | 2,61 | 2,1=>0xaf5ea5481020408505ebd7af6140810203d7b01ebd7af60bd
 | 2,575=>0xb162a5478f1e3c91223468d1a9bc78f1e3c78f23468d1a446
 | 2,510=>0xb366b568b162c5870e2c58b162c3870e1cfa3461c3870e1cf
 | 2,85=>0xaf5ead57cf9f3e7cf9f3e7cf9f3f7efdfcaa129fbf7efdfd0
 | 2,501=>0xb162a548f1e3c79731ebd7af66478f1e3bd7b1debd7af65bd
 | 2,76=>0xaf5ea5481020409d3624489127408102040810224489126c4
 | 2,11=>0xaf5ead585064c185060c2a50614283064c2830a14293060c1
 | _,_=>0
def recAt (j:Nat):Rq×Nat:=
 let w:=packedRecord j
 (⟨Fin.ofNat 10 (w%16),(w>>>4)%4,Fin.ofNat 14 ((w>>>6)%16),(w>>>10)%16384⟩,(w>>>24)%16)
def selected (o:Seat)(t:Fin 28)(e:Nat)(j:Nat):Rq×Nat:=
 let ix:=((chooseGroup e (seatKey o)) >>> (7*t.val))%128
 recAt ((groupWord ix >>> (6*j))%64)
def liveMask (t:Fin 28):Nat:=if t.val<24 then forbiddenWord t.val ||| 136 else if t.val<26 then 252 else 10120
def badVertex (t:Fin 28):F0:=if t.val=24 then 5 else if t.val=25 then 6 else if t.val=26 then 10 else 13
def anchors (t:Fin 28):List F0:=if t.val<26 then [2,4,7] else [8,9,3]
def other (t:Fin 28)(rq:Rq):Bool:=decide (t.val<24) || (anchors t).contains (vertex false rq.k) || no false rq (badVertex t)
def count (e:Nat)(t:Fin 28):Nat:=if t.val<24 then 5-e else 4-e
def allowed (o:Seat)(r:Rq×Nat):Bool:=
 if r.1.kind=0 then true else if r.1.kind=1 then safe o r.1.i && safe o (Fin.ofNat 14 r.1.a)
 else o r.1.i==4 || (List.finRange 4).any (fun j=>r.2.testBit j.val && o r.1.i==o (centers.getD j.val 0))
def sound (r:Rq×Nat):Prop:=valid false r.1 ∧ ∀j:Fin 4,r.2.testBit j.val=true→
 hitBy (centers.getD j.val 0) (fun z=>r.1.a.testBit z.val)
local instance (i j:F0):Decidable (aH i j):=decidable_of_iff _ (aK i j)
local instance (r:Rq×Nat):Decidable (sound r):=by unfold sound hitBy;infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem records: ∀j:Fin 64,sound (recAt j.val):=by decide +kernel
theorem chosenSound (o:Seat)(t:Fin 28)(e j:Nat):sound (selected o t e j):=records ⟨_,Nat.mod_lt _ (by decide:0<64)⟩
def check (o:Seat)(t:Fin 28)(e:Nat):Bool:=(List.range (count e t)).all (fun j=>
 let a:=selected o t e j
 (liveMask t).testBit (vertex false a.1.k).val && allowed o a && other t a.1 &&
 (List.range j).all (fun k=>let b:=selected o t e k
  no false a.1 (vertex false b.1.k) || no false b.1 (vertex false a.1.k)))
def normal (code:Nat):Seat:=
 let digit (q:Nat):Fin 5:=Fin.ofNat 5 (((code/q)%5+4)%5)
 seat (digit 1) (digit 5) (digit 25) (digit 125)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lookup_ok: ∀a b c d:Fin 5,∀e:Fin 3,occupied (seat a b c d)≤e.val→
 (e.val,seatKey (seat a b c d))∈positions:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem state_ok: ∀a b c d:Fin 5,let o:=seat a b c d;let q:=normal (seatKey o)
 centers.all (fun i=>decide (o i=4↔q i=4) && centers.all (fun j=>decide (o i=o j↔q i=q j)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem catalog:positions.all (fun p=>(List.finRange 28).all (fun t=>check (normal p.2) t p.1))=true:=by decide +kernel
def dominated (u m:Nat):Bool:=(List.finRange 10).all (fun k=> !u.testBit k.val || m.testBit (vertex false k).val)
def containsSeed (u:Nat)(t:Fin 28):Bool:=(List.finRange 10).all (fun k=>
 !(forbiddenWord t.val).testBit (vertex false k).val || u.testBit k.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem domains_check: ∀a b:Fin 32,let u:=32*a.val+b.val
 (domains.any (dominated u) || (List.finRange 28).any (fun t=>decide (t.val<24) && containsSeed u t))=true:=by decide +kernel
end
section
open Finset Selective Selective.Five ZeroCheck
local instance (i j:F0):Decidable (aH i j):=decidable_of_iff _ (aK i j)
def activeHosts (s:Sign):Finset (Fin 4):=univ.filter (fun f=>∃z,s f z=true)
structure Model (s:Sign)(E:Nat)(o:Seat):Prop where
 budget:(activeHosts s).card≤4-E
 seats:occupied o≤E
 canonical:o=seat (o 0) (o 1) (o 11) (o 12)
 hubs:active s 3 ∧ active s 7
 available:∀r:Rq×Nat,sound r → allowed (normal (seatKey o)) r=true → active s (vertex false r.1.k) → ∃f,meets false s r.1 f
set_option maxHeartbeats 0 in
theorem profileModel {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b)(pos:Ticket D b≃Fin 4)(ord:Ordering pos)
  {E:Nat}(V:Valid (family false) E (compile h hb pos))(inc:family false⊆aN 14 D):
  ∃o,Model (singletonAt (compile h hb pos)) E o:=by
 classical
 let T:=compile h hb pos;let s:=singletonAt T
 let atI (i:F0):=T.host (Fin.castAdd 4 i,0)
 let o:=seat (atI 0) (atI 1) (atI 11) (atI 12)
 let c:=normal (seatKey o)
 have st:=state_ok (atI 0) (atI 1) (atI 11) (atI 12)
 have rel (i:F0)(ic:i∈centers): (o i=4 ↔ c i=4) ∧ ∀j∈centers,o i=o j ↔ c i=c j:=by
  have z:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp st i ic)
  exact ⟨of_decide_eq_true z.1,fun j jj=>of_decide_eq_true (List.all_eq_true.mp z.2 j jj)⟩
 have mem (i:F0):i∈centers ↔ i∈family false:=by simp [family,centers]
 have actual {i:F0}(hi:i∈family false): o i=atI i:=by
  simp [family] at hi;rcases hi with rfl|rfl|rfl|rfl <;> rfl
 have same {i j:F0}(ii:i∈family false)(jj:j∈family false)(eq:c i=c j):whereRaw T i=whereRaw T j:=by
  have e:= ((rel i ((mem _).mpr ii)).2 j ((mem _).mpr jj)).mpr eq
  change o i=o j at e;rw [actual ii,actual jj] at e;exact congrArg Fin.val e
 have out {i:F0}(ii:i∈family false)(eq:c i=4):whereRaw T i=4:=by
  have e: o i=4 := (rel i ((mem _).mpr ii)).1.mpr eq
  rw [actual ii] at e;exact congrArg Fin.val e
 have safeC {i:F0}(ii:i∈family false)(sf:safe c i=true):knownSafe T (aN 14 D) i:=by
  rcases Bool.or_eq_true_iff.mp sf with r|r
  ·exact .inl (out ii (beq_iff_eq.mp r))
  obtain ⟨j,jj,yes⟩:=List.any_eq_true.mp r
  obtain ⟨cond,owner⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨diff,shoreE⟩:=Bool.and_eq_true_iff.mp cond
  have ij:i≠j:=fun eq=>by simp [eq] at diff
  have near:∀i∈centers,∀j∈centers,i≠j→shore i=shore j→∃n:F0,aH i n ∧ aH j n:=by decide +kernel
  obtain ⟨n,in',jn⟩:=near i ((mem _).mpr ii) j jj ij (beq_iff_eq.mp shoreE).symm
  exact .inr ⟨j,inc ((mem _).mp jj),n,ij,in',jn,same ((mem _).mp jj) ii (beq_iff_eq.mp owner)⟩
 let blank:=univ.filter (fun f:Fin 4=>∀z:F0,s f z=false)
 have bc:blank.card=E:=V.emptyCount
 have complement:activeHosts s=univ\blank:=by ext f;simp [activeHosts,blank]
 have budget:(activeHosts s).card≤4-E:=by rw [complement,card_sdiff_of_subset (subset_univ _),bc];simp
 have used:occupied o≤E:=by
  have sub:(centers.map o).toFinset.erase 4⊆blank.image Fin.castSucc:=by
   intro f hf;obtain ⟨nr,mem'⟩:=mem_erase.mp hf
   obtain ⟨i,icu,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp mem')
   have iv:=(mem i).mp icu
   have lim:(o i).val<4:=by have x:=(o i).isLt;have neq:(o i).val≠4:=fun eq=>nr (Fin.ext eq);omega
   let j:Fin 4:=⟨_,lim⟩;have eq:j.castSucc=o i:=Fin.ext rfl
   apply mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
   intro z;change T.value j.castSucc (singletonTest z)=false;rw [eq,actual iv];exact (V.located i iv).2.2.2.2 z
  exact (card_le_card sub).trans ((card_image_le).trans bc.le)
 have both (i j n:F0)(ii:i∈family false)(jj:j∈family false)(ij:i≠j)(ia:aH i n)(ja:aH j n):active s n:=
  (pair_profiles h hD hb pos ord (inc ii) (inc jj) ij ia ja).1
 refine ⟨o,budget,used,rfl,⟨both 11 12 3 (by decide) (by decide) (by decide) (by decide) (by decide),
  both 0 1 7 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,?_⟩
 rintro ⟨r,hit⟩ ⟨ok,hits⟩ ready act
 unfold valid at ok;dsimp only at ok
 by_cases kind:r.kind=0
 ·obtain ⟨f,on⟩:=act;exact ⟨f,on,by simp [no,kind]⟩
 by_cases one:r.kind=1
 ·simp [one] at ok
  obtain ⟨ii,jj,ij,ni,nj⟩:=ok
  have guards:safe c r.i=true ∧ safe c (Fin.ofNat 14 r.a)=true:=by simpa [allowed,one,c] using ready
  obtain ⟨f,yes,on⟩:=(pair_profiles h hD hb pos ord (inc ii) (inc jj) ij ni nj).2.1 (safeC ii guards.1) (safeC jj guards.2)
  refine ⟨f,yes,?_⟩
  intro z bad;simp [no,one] at bad
  exact Bool.eq_false_iff.mpr (fun hit=>bad.2 (on z bad.1 hit))
 ·simp only [kind,one,↓reduceIte] at ok;obtain ⟨ii,ni,negative,ci⟩:=ok
  let cut:Input:=fun z=>r.a.testBit z.val
  have ga:c r.i==4 || (List.finRange 4).any (fun j=>hit.testBit j.val && c r.i==c (centers.getD j.val 0)):=by
   simpa [allowed,kind,one,c] using ready
  have witness:∃f,s f (vertex false r.k)=true ∧ ∀z:F0,cut z=true→s f z=false:=by
   rcases Bool.or_eq_true_iff.mp ga with root|shared
   ·exact root_comparison_profile h hD hb pos ord (inc ii) ni (out ii (beq_iff_eq.mp root)) cut negative ci act
   obtain ⟨j,_,facts⟩:=List.any_eq_true.mp shared
   obtain ⟨hit',eq⟩:=Bool.and_eq_true_iff.mp facts
   have ctr:∀j:Fin 4,centers.getD j.val 0∈family false:=by decide +kernel
   exact shared_comparison_profile h hD hb pos ord (inc ii) (inc (ctr j)) ni (same ii (ctr j) (beq_iff_eq.mp eq)) cut negative ci (hits j hit') act
  obtain ⟨f,on,off⟩:=witness
  exact ⟨f,on,by simpa [no,one,kind,cut] using off⟩
end
section
open Finset Selective Selective.Five ZeroCheck
theorem obligations {s:Sign}{o:Seat}{e:Fin 3}(M:Model s e.val o)(t:Fin 28)
  (on:∀k:Fin 10,(liveMask t).testBit (vertex false k).val=true→active s (vertex false k)):
  ∃f:Fin (count e.val t)→Fin 4,Function.Injective f ∧ ∀j,
   let a:=(selected (normal (seatKey o)) t e.val j.val).1
   meets false s a (f j) ∧ other t a=true:=by
 classical
 have pos:(e.val,seatKey o)∈positions:=by
  rw [M.canonical];exact lookup_ok _ _ _ _ e (M.canonical ▸ M.seats)
 have ck:=List.all_eq_true.mp (List.all_eq_true.mp catalog _ pos) t (List.mem_finRange t)
 let O:=normal (seatKey o)
 let R (j:Fin (count e.val t)):=selected O t e.val j.val
 have localFacts (j:Fin (count e.val t)):=
  Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ck) j.val (List.mem_range.mpr j.isLt))
 have valid (j:Fin (count e.val t)):∃f,meets false s (R j).1 f:=by
  have h1:=Bool.and_eq_true_iff.mp (localFacts j).1
  have h2:=Bool.and_eq_true_iff.mp h1.1
  exact M.available (R j) (chosenSound ..) h2.2 (on _ h2.1)
 choose f hf using valid
 refine ⟨f,?_,fun j=>⟨hf j,(Bool.and_eq_true_iff.mp (localFacts j).1).2⟩⟩
 have diff {i j:Fin (count e.val t)}(lt:i.val<j.val):f j≠f i:=by
  exact disjoint_meets (hf j) (hf i) (List.all_eq_true.mp (localFacts j).2 i.val (List.mem_range.mpr lt))
 intro i j eq;apply Fin.ext
 rcases lt_trichotomy i.val j.val with lt|same|gt
 ·exact (diff lt eq.symm).elim
 ·exact same
 ·exact (diff gt eq).elim
set_option maxHeartbeats 0 in
theorem raw_domains {s:Sign}{o:Seat}{e:Fin 3}(M:Model s e.val o):
  ∃m∈domains,dominated (ZeroCheck.total false s) m=true:=by
 classical
 let u:=ZeroCheck.total false s
 have bound:u<1024:=encode_bound (united false s)
 let a:Fin 32:=⟨u/32,by omega⟩;let b:Fin 32:=⟨u%32,Nat.mod_lt _ (by decide)⟩
 have eq:32*a.val+b.val=u:=by dsimp [a,b];omega
 have result:=domains_check a b
 dsimp only at result;rw [eq] at result
 rcases Bool.or_eq_true_iff.mp result with yes|bad
 ·exact List.any_eq_true.mp yes
 obtain ⟨t,_,ck⟩:=List.any_eq_true.mp bad
 obtain ⟨small,contains⟩:=Bool.and_eq_true_iff.mp ck
 have cut:t.val<24:=of_decide_eq_true small
 have act (k:Fin 10)(on:(liveMask t).testBit (vertex false k).val=true):active s (vertex false k):=by
  simp only [liveMask,cut,↓reduceIte,Nat.testBit_or,Bool.or_eq_true] at on
  rcases on with y|y
  ·have z:=List.all_eq_true.mp contains k (List.mem_finRange _)
   exact (total_on ..).mp (by simpa [y] using z)
  ·have hubs:∀k:Fin 10,(136:Nat).testBit (vertex false k).val=true→vertex false k=3∨vertex false k=7:=by decide +kernel
   rcases hubs k y with eq|eq
   ·exact eq ▸ M.hubs.1
   ·exact eq ▸ M.hubs.2
 obtain ⟨f,inj,hs⟩:=obligations M t act
 let lift (j:Fin (count e.val t)):{h//h∈activeHosts s}:=⟨f j,mem_filter.mpr ⟨mem_univ _,_,(hs j).1.1⟩⟩
 have ct:=Fintype.card_le_of_injective lift (fun _ _ eq=>inj (congrArg Subtype.val eq))
 have diff:5-e.val≤(activeHosts s).card:=by simpa [count,cut] using ct
 have budget:=M.budget;have lim:=e.isLt;omega
theorem anchor_host {s:Sign}{o:Seat}{e:Fin 3}(M:Model s e.val o)(t:Fin 28)(big:24≤t.val)
  (on:∀k:Fin 10,(liveMask t).testBit (vertex false k).val=true→active s (vertex false k))
  (g:Fin 4)(bad:s g (badVertex t)=true):∃z∈anchors t,s g z=true:=by
 classical
 by_contra none
 obtain ⟨f,inj,real⟩:=obligations M t on
 have neq (j:Fin (count e.val t)):f j≠g:=by
  intro eq
  have z:=(real j).2
  simp only [other,show ¬t.val<24 by omega,decide_false,Bool.false_or,Bool.or_eq_true] at z
  rcases z with yes|cross
  ·exact none ⟨_,List.contains_iff_mem.mp yes,eq ▸ (real j).1.1⟩
  ·have off:=(real j).1.2 _ cross
   rw [eq,bad] at off;contradiction
 let X:=(activeHosts s).erase g
 have gm:g∈activeHosts s:=mem_filter.mpr ⟨mem_univ _,_,bad⟩
 let lift (j:Fin (count e.val t)):{h//h∈X}:=
  ⟨f j,mem_erase.mpr ⟨neq j,mem_filter.mpr ⟨mem_univ _,_,(real j).1.1⟩⟩⟩
 have ct:=Fintype.card_le_of_injective lift (fun _ _ eq=>inj (congrArg Subtype.val eq))
 have diff:4-e.val≤X.card:=by simpa [count,show ¬t.val<24 by omega] using ct
 have size:X.card+1=(activeHosts s).card:=card_erase_add_one gm
 have budget:=M.budget;have lim:=e.isLt;omega
end
end Positive22
end Physical
section
open Finset
structure Relabel where
 v:F0→F0
 bij:Function.Bijective v
 e:Fin 21→Fin 21
 r:Fin 35→Fin 35
 c:Fin 56→Fin 56
 tests:∀a x,testInput (c a) (v x)=testInput a x
 singles:∀x,c (singletonTest x)=singletonTest (v x)
 rows:∀a,c (rowTest a)=rowTest (r a)
 outs:∀a,decide (35≤(c a).val)=decide (35≤a.val)
 flags:∀a,r (flagRow a)=flagRow (e a)
 crits:∀a,c (criticalTest a)=criticalTest (e a)
 endsMap:∀a x,((ends a).1=x ∨ (ends a).2=x) → (ends (e a)).1=v x ∨ (ends (e a)).2=v x
 adj:∀x y,aQ x y=true → aQ (v x) (v y)=true
namespace Relabel
def label {q:Nat}(v:F0→F0)(z:Fin (14+q)):Fin (14+q):=Fin.addCases (fun n=>Fin.castAdd q (v n)) (Fin.natAdd 14) z
def port {q:Nat}(v:F0→F0)(p:Port q):Port q:=(label v p.1,p.2)
theorem inverse {q:Nat}{v u:F0→F0}(inv:∀x,u (v x)=x)(p:Port q):port u (port v p)=p:=by
 rcases p with ⟨z,b⟩;induction z using Fin.addCases <;> simp [port,label,inv]
def pull {q:Nat}(M:Relabel)(T:Tables q):Tables q where
 value g a:=T.value g (M.c a)
 host p:=T.host (port M.v p)
 live p:=T.live (port M.v p)
 row p a:=T.row (port M.v p) (M.r a)
 col p a:=T.col (port M.v p) (M.c a)
theorem lit {q:Nat}(M:Relabel)(T:Tables q)(p:Fin (14+q))(a:Fin 56):
  (M.pull T).literal p a=T.literal (label M.v p) (M.c a):=by
 induction p using Fin.addCases <;> simp [Tables.literal,pull,label,M.tests]
set_option maxHeartbeats 0 in
theorem valid_pull {q E:Nat}{I J:S0}{T:Tables q}(M:Relabel)(sets:∀i∈J,M.v i∈I)
   (V:Valid I E T):Valid J E (M.pull T):=by
 classical
 let iso:=Equiv.ofBijective M.v M.bij
 let inv:=iso.symm
 have back (x:F0):inv (M.v x)=x:=iso.symm_apply_apply x
 have forth (x:F0):M.v (inv x)=x:=iso.apply_symm_apply x
 have raw (x:F0)(k:Fin 2):port M.v (Fin.castAdd q x,k)=(Fin.castAdd q (M.v x),k):=by simp[port,label]
 have feat (x:Fin q)(k:Fin 2):port M.v (Fin.natAdd 14 x,k)=(Fin.natAdd 14 x,k):=by simp[port,label]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro a;exact (V.output (M.c a)).trans (M.outs a)
 ·intro j a d imp yes;apply V.monotone j (M.c a) (M.c d) _ yes
  intro x;rw[←forth x,M.tests,M.tests];exact imp _
 ·rw[←V.emptyCount];apply congrArg Finset.card;ext j
  simp only [mem_filter,mem_univ,true_and,pull,M.singles]
  exact ⟨fun h x=>forth x ▸ h (inv x),fun h x=>h _⟩
 ·intro x hx j;change T.value _ (M.c (singletonTest x))=false
  rw[M.singles];exact V.noIneligibleSingleton _ (sets x hx) j
 ·intro g a d hp hn
  change T.value g (M.c (rowTest a))=true at hp;rw[M.rows] at hp
  obtain ⟨p,owns,uniq⟩:=V.coverage g (M.r a) (M.c d) hp hn
  refine ⟨port inv p,?_,?_⟩
  ·change T.host (port M.v (port inv p))=g ∧ T.row (port M.v (port inv p)) (M.r a)=true ∧ T.col (port M.v (port inv p)) (M.c d)=true
   rw[inverse forth];exact owns
  ·intro s hs;exact (inverse back s).symm.trans (congrArg (port inv) (uniq (port M.v s) hs))
 ·intro p a hp;have hs:=V.rowSound (port M.v p) (M.r a) hp
  refine ⟨hs.1,?_,?_⟩
  ·change T.value _ (M.c (rowTest a))=true;rw[M.rows];exact hs.2.1
  ·rw[lit,M.rows];exact hs.2.2
 ·intro p a hp;have hs:=V.colSound (port M.v p) (M.c a) hp
  exact ⟨hs.1,hs.2.1,(lit M T p.1 a).trans hs.2.2⟩
 ·intro j k hp
  change T.live (port M.v (Fin.natAdd 14 j,k))=true at hp
  change j.val<(T.host (port M.v (Fin.natAdd 14 j,k))).val
  rw[feat] at hp ⊢;exact V.earlier j k hp
 ·intro x hx;change T.live (port M.v (Fin.castAdd q x,1))=false
  rw[raw];exact V.onePort _ (sets x hx)
 ·intro x hx
  obtain ⟨live,fr,fc,early,off⟩:=V.located (M.v x) (sets x hx)
  dsimp only [pull];rw[raw]
  refine ⟨live,?_,?_,?_,?_⟩
  ·intro a inc;rw[M.flags];exact fr _ (M.endsMap a x inc)
  ·rintro a ⟨y,xy,cy⟩;rw[M.crits];apply fc
   refine ⟨M.v y,(aK ..).mp (M.adj x y ((aK ..).mpr xy)),?_⟩
   rw[←M.crits,M.tests];exact cy
  ·intro a d imp j lo;apply early _ _ _ j lo
   intro u ne
   have different:inv u≠x:=fun eq=>ne ((forth u).symm.trans (congrArg M.v eq))
   rw[←forth u,M.tests,M.tests];exact imp _ different
  ·intro a;rw[M.singles];exact off _
end Relabel
end
namespace Physical.Positive22
namespace Flip
open Finset ZeroCheck
def v (g:Fin 9)(i:Fin 14):Fin 14:=Fin.ofNat 14 (((#[0x2106543a987dcb,0x8cb9ad74563201,0x9bcad872453610,0x9cb8da74263510,0xacbd8976243501,0x51042638da79cb,0xdbc89a75623410,0xdcba9876543210,0x6015423da978bc]:Array Nat)[g.val]?.getD 0 >>> (4*i.val))%16)
def e (g:Fin 9)(i:Fin 21):Fin 21:=Fin.ofNat 21 (((#[0x28309379832181282b8f15d1aa,0xd63a2f84a935a9263a022010a3,0x7419ac73e3052d33a488518820,0xd730e644e925a92f8c08518440,0x1494ce8331ae5a9308bc4101483,0x1348ae4404c1812f24e275b68a,0x117c2929a0e652d2e6b0a418440,0x149ca307b9ac5a928398a418820,0x57205064c8f00d3209a8d544eb]:Array Nat)[g.val]?.getD 0 >>> (5*i.val))%32)
def r (k:Fin 9)(a:Fin 35):Fin 35:=if h:a.val<21 then flagRow (e k ⟨a.val,h⟩) else
 ⟨21+(v k ⟨a.val-21,by have:=a.isLt;omega⟩).val,by have:=(v k ⟨a.val-21,by have:=a.isLt;omega⟩).isLt;omega⟩
def c (k:Fin 9)(a:Fin 56):Fin 56:=if h:a.val<21 then criticalTest (e k ⟨a.val,h⟩) else
 if h2:a.val<35 then singletonTest (v k ⟨a.val-21,by omega⟩) else flagTest (e k ⟨a.val-35,by have:=a.isLt;omega⟩)
set_option maxHeartbeats 0 in
theorem vv: ∀g:Fin 9,∀i,v g (v g i)=i:=by decide +kernel
set_option maxHeartbeats 0 in
theorem vI: ∀g:Fin 9,∀i,i∈family false→v g i∈family false:=by decide +kernel
set_option maxHeartbeats 0 in
theorem tc : ∀g:Fin 9,∀i x,testInput (c g i) (v g x)=testInput i x:=by decide +kernel
set_option maxHeartbeats 0 in
theorem singles: ∀g:Fin 9,∀x,c g (singletonTest x)=singletonTest (v g x):=by decide +kernel
set_option maxHeartbeats 0 in
theorem rows: ∀g:Fin 9,∀a,c g (rowTest a)=rowTest (r g a):=by decide +kernel
set_option maxHeartbeats 0 in
theorem outs: ∀g:Fin 9,∀a,decide (35≤(c g a).val)=decide (35≤a.val):=by decide +kernel
set_option maxHeartbeats 0 in
theorem flags: ∀g:Fin 9,∀a,r g (flagRow a)=flagRow (e g a):=by decide +kernel
set_option maxHeartbeats 0 in
theorem crits: ∀g:Fin 9,∀a,c g (criticalTest a)=criticalTest (e g a):=by decide +kernel
set_option maxHeartbeats 0 in
theorem edgeMap: ∀g:Fin 9,∀a x,((ends a).1=x∨(ends a).2=x)→(ends (e g a)).1=v g x∨(ends (e g a)).2=v g x:=by decide +kernel
set_option maxHeartbeats 0 in
theorem adjMap : ∀g:Fin 9,∀x y:F0,aQ x y=true→aQ (v g x) (v g y)=true:=by decide +kernel
def map (g:Fin 9):Relabel where
 v:=v g
 bij:=⟨fun _ _ eq=>(vv g _).symm.trans ((congrArg (v g) eq).trans (vv g _)),fun x=>⟨v g x,vv g x⟩⟩
 e:=e g
 r:=r g
 c:=c g
 tests:=tc g
 singles:=singles g
 rows:=rows g
 outs:=outs g
 flags:=flags g
 crits:=crits g
 endsMap:=edgeMap g
 adj:=adjMap g
def dual (g:Fin 9)(T:Tables 4):Tables 4:=(map g).pull T
theorem valid_dual (g:Fin 9){E:Nat}{T:Tables 4}(V:Valid (family false) E T):Valid (family false) E (dual g T):=(map g).valid_pull (vI g) V
end Flip
section
open Finset Surplus Selective Selective.Five ZeroCheck
def MissingRule:Prop:=∀{E:Nat}{T:Tables 4},Valid (family false) E T→
 (∀z∈([4,13]:List F0),∀f:Fin 4,singletonAt T f z=false)→False
def FullRule:Prop:=∀{E:Nat}{T:Tables 4},Valid (family false) E T→
 (∀z∈([2,3,4,5,6,7]:List F0),active (singletonAt T) z)→
 (∀z∈([8,9]:List F0),∀f:Fin 4,singletonAt T f z=false)→
 (∀(f:Fin 4)(z:F0),z∈([5,6]:List F0)→singletonAt T f z=true→∃y∈([2,4,7]:List F0),singletonAt T f y=true)→False
def octagon (u:Nat):Bool:=(List.finRange 8).all (fun g=>rawUnion false u (Flip.v g.castSucc 4) || rawUnion false u (Flip.v g.castSucc 13))
set_option maxHeartbeats 0 in
theorem cut_check: ∀a b:Fin 32,let u:=32*a.val+b.val
 u.testBit 1=true→u.testBit 5=true→(domains.any (dominated u) && octagon u)=true→u=63∨u=994:=by dsimp only;decide +kernel
def mirror (d:Bool)(z:F0):F0:=if d then Flip.v 8 z else z
def shape (d:Bool):Nat:=if d then 994 else 63
def witnessIndex (d:Bool)(z:F0):Fin 28:=if d then (if z=5 then 26 else 27) else (if z=5 then 24 else 25)
set_option maxHeartbeats 0 in
theorem inputs : ∀d, (∀z∈([2,3,4,5,6,7]:List F0),rawUnion false (shape d) (mirror d z)=true) ∧
 (∀z∈([8,9]:List F0),rawUnion false (shape d) (mirror d z)=false):=by decide +kernel
set_option maxHeartbeats 0 in
theorem anchors_ok: ∀d,∀z∈([5,6]:List F0),let t:=witnessIndex d z
 (24≤t.val∧badVertex t=mirror d z∧(∀k:Fin 10,(liveMask t).testBit (vertex false k).val=true→(shape d).testBit k.val=true) ∧
 ∀x∈anchors t,∃y∈([2,4,7]:List F0),x=mirror d y):=by dsimp only;decide +kernel
set_option maxHeartbeats 0 in
theorem active_union {s:Sign}(mark:∀z∈family false,¬active s z)(z:F0):
  rawUnion false (ZeroCheck.total false s) z=true↔active s z:=by
 constructor
 ·intro yes;obtain ⟨k,_,ok⟩:=List.any_eq_true.mp yes
  obtain ⟨same,on⟩:=Bool.and_eq_true_iff.mp ok
  exact beq_iff_eq.mp same ▸ (total_on ..).mp on
 ·intro yes
  have all:∀z:F0,z∈family false ∨ ∃k:Fin 10,vertex false k=z:=by decide +kernel
  rcases all z with bad|⟨k,rfl⟩
  ·exact (mark z bad yes).elim
  ·exact List.any_eq_true.mpr ⟨k,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨by simp,(total_on ..).mpr yes⟩⟩
set_option maxHeartbeats 0 in
theorem mixedAt (absent:MissingRule)(full:FullRule){D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}
  (hb:dz 14 D b)(pos:Ticket D b≃Fin 4)(ord:Ordering pos)(ident:aN 14 D=family false)
  (V:Valid (family false) (bu 14 D) (compile h hb pos)):False:=by
 classical
 let T:=compile h hb pos;let s:=singletonAt T;let E:=bu 14 D
 have cap:E≤2:=atMostTwoEmpty h hD hb pos ord ident V
 let e:Fin 3:=⟨E,by omega⟩
 obtain ⟨o,M⟩:=profileModel h hD hb pos ord V (ident ▸ Subset.rfl)
 let u:=ZeroCheck.total false s
 have mark (z:F0)(hi:z∈family false):¬active s z:=by
  rintro ⟨f,on⟩;have no:=V.noIneligibleSingleton z hi f;exact Bool.noConfusion (on.symm.trans no)
 have ison (z:F0):rawUnion false u z=true↔active s z:=active_union mark z
 have cover:octagon u=true:=by
  apply List.all_eq_true.mpr;intro t _
  by_contra none
  apply absent (Flip.valid_dual t.castSucc V)
  intro z hz f
  change T.value f.castSucc (Flip.c t.castSucc (singletonTest z))=false
  rw [Flip.singles]
  apply Bool.eq_false_iff.mpr;intro on
  have y:rawUnion false u (Flip.v t.castSucc z)=true:=(ison _).mpr ⟨f,on⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  ·exact none (Bool.or_eq_true_iff.mpr (.inl y))
  ·exact none (Bool.or_eq_true_iff.mpr (.inr y))
 have finite:∃d:Bool,u=shape d:=by
  have bound:u<1024:=encode_bound (united false s)
  let a:Fin 32:=⟨u/32,by omega⟩;let b:Fin 32:=⟨u%32,Nat.mod_lt _ (by decide)⟩
  obtain ⟨m,mem,ok⟩:=raw_domains (e:=e) M
  have cut:=cut_check a b
  dsimp only at cut
  rw [show 32*a.val+b.val=u by dsimp [a,b];omega] at cut
  have h3:u.testBit 1=true:=(total_on false s (1:Fin 10)).mpr M.hubs.1
  have h7:u.testBit 5=true:=(total_on false s (5:Fin 10)).mpr M.hubs.2
  rcases cut h3 h7 (Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨m,mem,ok⟩,cover⟩) with lo|hi
  ·exact ⟨false,lo⟩
  ·exact ⟨true,hi⟩
 obtain ⟨d,eq⟩:=finite
 let transformed:=if d then Flip.dual 8 T else T
 have VV:Valid (family false) E transformed:=by cases d <;> first | exact V | exact Flip.valid_dual 8 V
 have value (f:Fin 4)(z:F0):singletonAt transformed f z=s f (mirror d z):=by
  cases d
  ·rfl
  ·change T.value f.castSucc (Flip.c 8 (singletonTest z))=T.value f.castSucc (singletonTest (Flip.v 8 z))
   rw [Flip.singles]
 apply full VV
 ·intro z mem
  obtain ⟨f,on⟩:=(ison (mirror d z)).mp (eq ▸ (inputs d).1 z mem)
  exact ⟨f,(value _ _).trans on⟩
 ·intro z mem f
  rw [value];apply Bool.eq_false_iff.mpr;intro on
  have yes:=(ison _).mpr ⟨f,on⟩
  rw [eq,(inputs d).2 z mem] at yes;contradiction
 ·intro f z mem on
  obtain ⟨big,idx,pre,labels⟩:=anchors_ok d z mem
  have act (k:Fin 10)(yes:(liveMask (witnessIndex d z)).testBit (vertex false k).val=true):active s (vertex false k):=
   (total_on ..).mp (show u.testBit k.val=true by rw [eq];exact pre k yes)
  rw [value,←idx] at on
  obtain ⟨x,inc,fx⟩:=anchor_host (e:=e) M (witnessIndex d z) big act f on
  obtain ⟨y,yi,rfl⟩:=labels x inc
  exact ⟨y,yi,(value ..).trans fx⟩
end
end Physical.Positive22
end Fano.Holes
end
section
namespace Fano.Holes.Slots
def negativeSingletons {q}(off:List F0):List (List (Literal q)):=
 off.flatMap (fun z=>(List.finRange q).map (fun f=>[neg (.value f.castSucc (singletonTest z))]))
def supportedLines {q}(triggers on:List F0):List (List (Literal q)):=
 (List.finRange q).flatMap (fun f=>triggers.map (fun z =>
  neg (.value f.castSucc (singletonTest z))::on.map (fun x=>pos (.value f.castSucc (singletonTest x)))))
def valueRules {q}(off triggers on:List F0)(F:List (List (Literal q))):=
 F++(negativeSingletons off++supportedLines triggers on)
theorem valueRules_sat {q}{w:Atom q→Bool}(off triggers on:List F0)(F:List (List (Literal q)))
  (valid: ∀l∈F,∃p∈l,w p.2=p.1)
  (banned: ∀z∈off,∀f:Fin q,w (.value f.castSucc (singletonTest z))=false)
  (support: ∀(f:Fin q)(z:F0),z∈triggers →w (.value f.castSucc (singletonTest z))=true →
   ∃x∈on,w (.value f.castSucc (singletonTest x))=true)
  : ∀l∈valueRules off triggers on F,∃p∈l,w p.2=p.1:=by
 intro l hl
 rcases List.mem_append.mp hl with orig|rest
 ·exact valid l orig
 rcases List.mem_append.mp rest with negs|rest
 ·obtain ⟨z,hz,part⟩:=List.mem_flatMap.mp negs
  obtain ⟨f,_,rfl⟩:=List.mem_map.mp part
  exact ⟨_,List.mem_cons_self,banned z hz f⟩
 ·obtain ⟨f,_,part⟩:=List.mem_flatMap.mp rest
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp part
  cases h:w (.value f.castSucc (singletonTest z)) with
  | false=>exact ⟨_,List.mem_cons_self,h⟩
  | true =>
   obtain ⟨x,hx,posx⟩:=support f z hz h
   exact ⟨pos (.value f.castSucc (singletonTest x)),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩),posx⟩
end Fano.Holes.Slots
end
section
namespace SchemaMixedMissing
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay
noncomputable section
def schemaData : List Nat :=
 Packing.accumulate (Packing.decode [0,65,0,0,0,0,69,28,0,0,16,40,0,0,56,14,26,0,1025,0,20,0,2881,1537,0,0,0,0,32,0,34,42,0,0,52,46,0,0,4,10,0,50,62,0,18,577,0,0,24,1153,0,0,1473,30,22] [0x6edc18dce6d0166b6ee0fef273880b35b7707f7eba7df70f3b3f6514f733e755bf58766f927ecfd98daaab9fcfb3f650b0b4bd9fb46581258d67d9ccdf92559,
0x109013ef3f781be9f460643f8603d3488c2169d085a742169d085a320c6856907f42b483fa15a41fd0adcdf03e44c1bd387ef4e1fbd387ef4a151f87ebbabb83f,
0x27ff81a41fc881a61f818878f7781321fc0de1dfe0690fe06f050b053b7cc00795c027551bdac173001e57009d56009d555eccdb64fee1bfe210718f410dcc1bc3879b87ee04efef758c,
0x43ffc0d20fe440d30fc0c431fed024c]) 0
def saltData : List Nat :=
 Packing.decode [0,4,0,0,0,10,8,6,2] [0x728fefbe5bba856b44e7f8511041d48066a13f17c52fd6af,
0x3fdca60a5494a57b641495d16d2a6d]
def actions : List Nat :=
 Packing.decode [0,0,0,0,0,4,10,8,0,6,16,0,18,0,14,0,22,12,0,20,2] [0xf5b7095f5ad7e76b65d7f78f09da90d44e9d32eb6e5b7eb5afced6905d72eaa63b3adbcddffe98395d6de6ee5b75f9dad07bcce5756b,
0xe76b4f6676a730ebf5ad7e7d97a1537adbcdd87bfee8294ce4f5778dbcb8cf6cddc6f4f31bbccd83d79dd5d2fa36c76d356d743ea7b9da31ecce,
0x12fb875ff8ed670ca56e371ba22aee769c75b3b2ea639b9c079494d9a26a4b2fb96d935ee5f4662dbacddc6e37765826f35b8dc6ecc339310ab5a8a,
0x171b8dd8faf6c8d8a76937295b8dc6ee5d74bb97dcb6f937a8b4339513ab9d638d923ca4e366a8d49676956d5ca8d8d24dbc258ed9ddf1ae975a6,
0xd4d93261b0925b7333866d44d3de9ce77b05830cdeced28eb6741c6cd3ca526cd53525a5dcbee5b64d7b1f25de9ee52b]
def banned:List F0:=[4,13]
def triggers:List F0:=[]
def anchors:List F0:=[]
def S:Finset F0:={0,1,11,12}
def F := RectangleCompile.compile (slotHash (q:=4) 512 99 (saltTree saltData)) (valueRules banned triggers anchors (addDefinitions S (parseTheory S schemaData)))
def instructions:Plan:=readPlans 140 actions []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem unsat : ¬ FormulaSat F := checkPlan_sound (p:=instructions) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 4}(V:Valid S E T)
  (no: ∀z∈banned,∀f:Fin 4,T.value f.castSucc (singletonTest z)=false)
  :False:=by
 have hs:=tableSchema V (Or.inr (by decide +kernel))
 exact unsat (RectangleCompile.compile_sat (eval S (ordered T)) _ _
  (valueRules_sat _ _ _ _ (addDefinitions_sat _ (parseTheory_sat schemaData hs) hs) no (by simp [triggers])))
end
end SchemaMixedMissing
end
section
namespace SchemaMixedFullAnchor
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay
noncomputable section
def schemaData:List Nat:=SchemaCatalog1.atCase 1
def indexed := StaticSorted.pieceData 0x814066cceeb46ef260cd97dd20d9e1005b2bba4483ae03b64771038752066c76dda6ee8200d8cdbb641b502db12b49a7b6904360962b38584896beac0e68ab60cd7a5790dd5001dae4aa71d241c0b5c554a34480476b529de6e80210d65529ce10011dabca261b9c020356d42438340406ac27f8706011cd544ff0c0c001da9e9da1c169c37517312392c00069fa5047840080d3d49b4dc74819a7291a9c0e00034cf1c73b1800769461ea742a60cd1ec0dce854819a2c7db9c0a180b450fb790140006861e42741240cd02b9b4e820001a0071e9e029c4b3ece19340528e67b9c32600a410cf23744e0112059e16e49a0208433a6d6138040006739aab260380eadd32f4e006c195a66129c009832b14b173a0120655b947e7000912ab3288cd000d1f55049e05801335a848c7090024144b504e100031c88c9e3ce000421501349058007021f266137000d413b4c6a680014087117bcdc002644dc2f01980046c992598140008012d8a1010000da25112a494001704821d8840001a08a821c090002020b41d810000282108300d000038c190601800000080000008 0x1f3e3e7c03ef80baba7c7c3e3e00f9f1f3e01b0db6182c315824afcc00fda5a424242423d3d24241f1f004444444407cf8f9f00bd2f4adab69e2788ea3a7f1fc1f07c0f83e00323468d1a34674e860c183007c7c5d5d3e3e1f1f00468d1a3468ce9d0c18306008a7c4c3e0d8a7c4c3e0ef8f87a7a4a4a3e3e00f77bb61b0c26130984bb5da91489d4e9f8fc0201241e41e3e0c20be0b28ae892c8f08347f80fe63e1b7574f8f87c7c01c177c9071f22243d84b0960f806ddd77561584e5394691a3ecfb16c5b11044110440f83e07c1f0017bddf5cd633dce739c7d1b46d00bf05d1743e0f81f07c007afaf9dc5c5b3dbdbcbc9f9f9e9e8181e05815e762d8b5b511444f325c971e41d073ff7adeb789e4791685a11044110440f43d0982607c1f00121f21f20007f111111101f1f17574f8f87c7c01ffe9e9cb6f6f50f4f4d67a7a5c0100181818181818169690d0d0d0cf4f494947c7c01858585858585696911111110f4f498987c7c01735cd54551354d516458f73dc8220882208822087e1f87c17c5d1003e0841f07c007d7d7d7d7d7d787877775a5a595942423d3d3c3c1f1f1e1e01010044444405e2ae71ee3a46d8cd17e2c3f35049ed3aa754de9bd34a694c698cff1edf9fb14a9e4ba4112823d9d05a260479f6737370706d6d6a6a6767646438b5322eaaa779797979797972d334342d95958f01010101007f1fd5f8bede64cbb95b27e08c037eefddf5beb77aebd88af300dfe2053fc01e448762c58a03111088880014e9c9912088d1a2c5c920ffddcccbbbaa886644beb7b0a28b847d7672706c6a635c0d0d0600ffbbc9ca30398c6318c520c3d3c5a97b7b6f6f63635757514f4f474335271708faec9e92928478782a1c0febf2777ad93c9e371b87c3e07036fa8cf2773b9bcda6d30984aa552792c863f1a8cc5226cb63b198cbf5cae4f453261147c0ff4f2eeece8e6e2e0dcd5cec7bdb6afa89a85847f7e797979747474706e6a68615a120e0d0501d99995540009982827c7c767670706d6c6c686767605b5a524b443d0f00 55 10 13 4 4 59 825

def schemaKeys:=schemaData ++ StaticSorted.gateSchemas ((List.range 825).map indexed.1) 0x124924924925124924924924894924948925224924924924924924924924924913b6db2d224a24924925b6db2d2249124924924edb2496c94892892d248b48b2c4924924924a4492924928492492494b2c924924a451250924924925451450924924924924a4912492492492512565a4916936589296db6db45b6db6db6db2cb124924924924929249249489252252489249689252252586596db2a49244930c324892491a64b6256db6db6ca9249084992492db52492312492b124acb65
def actions : List Nat := Packing.replayData (Packing.decode [0,0,0,0,0,0,1,5,29,21,11,13,3] [0x1fdfa5f2f9bfd0533af99fde40,
0x7ef2a657e5f67d3cd97c97f9b,
0x19dc9b7ecf2d10dfefe72fa7e5,
0x1e5afb97159de5913ba11275fb3cb,
0x1c72b97143b29a113f85df4cabb267b,
0x1ddff37cfe6db67fcbc54cfb,
0xec32ff9af7cfb365973fa72d910,
0x1b6e66d7f237fbcffcb29bf]) (Packing.decode [0,0,18,0,12,14,0,16,0,0,0,203,20,0,293,0,0,6,8,217,0,0,121,0,71,841,0,0,325,263,10] [0x560e0c9085fb6de5102041a38814cc3775695fcbd9a17eb8afe9349a102435723daecf5dfcdce150dd19188a944fa75de4a320c0a85922df1ea4a6185082e0cf07ca418aa3041,
0x3b4695de4a3173e95f6681fbbf93e93ae462e3d77f375de4a32bc3cc82a7dbccafe6e156fa30ff0763923c120864f0a8d64627246ba55400cd0763c9745e3c9623,
0xd5815054c7289b218b8f042a32daef2518fe6e7a7cfa752a742801aa65bae9f83e4b11ac1c19210bf6dbca2040834710299bfc1c8c3fc1d69171ebf94e95e2ee9f1f7252b71,
0x364ba3110b919c697a81d4a10caf0b5f7fa5fc176d17d187faf7daa3259ff8e92a3194fde82a63944d92c5c6524163ca27d38d3a9423c9466f4729f6f8f88c169037a3,
0xf6b1b1dfe0e3995e16beff4bf9b6ecbebdfbba5a875d2f6c650e0b039d4071d85f8e27fb4944e34bd41647fbfcb7edab89c69d4a136aff4fa4f4f82a6fe0e513c9,
0x77abfaedd6d2e4ea33fa246bc32e5ba87d32f07ca1920918799712843f9fcbc9636435465a5127baf4f1775df757eed36c85b8a24d235c9fbf2f27d30d792bc44ae77,
0x7b59dbe1922874921d228180a038322fc18081ea6daa6ca5b060669868397e38a256324215d4af142058da4aad295e4dc6043fed37d7fe0026019c7e4a5216176da427fb23c7c7,
0x1930215196ca8c82c5ac4da0c2a65bae950748abd8fbf84f9c1969bf15247710204b8f6b231d1737e4d19338166fc981a6fd9d069355b0db6ba5446b4d117e2a48ee2040971]) (Packing.decode [0,0,16,0,14,6,0,0,18,8,0,0,12,10,4] [0x1862afc3362b5e9ab43e281b5eb23b14803cb5dac1016edd7fbe4bafcd22bf4d3b29846a8ac5a351a220bb5dccecd3b1cf577ab8b36dedae7,
0x232e9ebf60512affb8a11594566033697e9e60b149f99c4a04a327381a12d5f7ef15062f3fa28faeecd5c15ee88447602dbe5d3cef074530aedff,
0x21214de87c890cd91f3141b9d9a7d1cba817628c41ba2ad81ee1ced487fde007e589868bc51873ef0b2666ed5f659acb21]) (Packing.decode [0,0,18,4,0,0,14,10,16] [0x1db101a06652f1e8feb97435f53bd72b1])
def banned:List F0:=[8,9]
def triggers:List F0:=[5,6]
def anchors:List F0:=[2,4,7]
def needed:List F0:=[2,3,4,5,6,7]
def S:Finset F0:={0,1,11,12}
def F := StaticSorted.formula (q:=4) indexed.1 indexed.2 (valueRules banned triggers anchors (requireSupports needed (parseTheory S schemaKeys)))
def instructions:Plan:=readPlans 509 actions []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem unsat : ¬ FormulaSat F := checkPlan_sound (p:=instructions) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 4}(V:Valid S E T)
  (support: ∀ x∈needed,∃ f:Fin 4,T.value f.castSucc (singletonTest x)=true)
  (no: ∀z∈banned,∀f:Fin 4,T.value f.castSucc (singletonTest z)=false)
  (anchor: ∀(f:Fin 4)(z:F0),z∈triggers→T.value f.castSucc (singletonTest z)=true → ∃x∈anchors,T.value f.castSucc (singletonTest x)=true)
  :False:=by
 have hs:=tableSchema V (Or.inr (by decide +kernel))
 exact unsat (StaticSorted.formula_sat (by decide) (eval S (ordered T)) _ _ _
  (valueRules_sat _ _ _ _ (requireSupports_sat _ (parseTheory_sat schemaKeys hs) support) no anchor))
end
end SchemaMixedFullAnchor
end
section
namespace Fano.Holes.Physical.Positive22
open Finset Surplus ZeroCheck
theorem mixedClosed {D:aJ}(h:a9 14 D)(hd:be D)(size:D.length=27)(ident:aN 14 D=({0,1,11,12}:S0)):False:=by
 obtain ⟨b,hb⟩:=dB bn h.1 (bl hd)
 obtain ⟨pos,ord⟩:=ordered_features h size hb
 have count:(aN 14 D).card=4:=by rw [ident];decide
 let f:=pos.trans (finCongr count)
 have order:Ordering f:=fun u v=>ord u v
 have V:=validFor h hd hb f order
 rw [ident] at V
 exact mixedAt (fun v no=>SchemaMixedMissing.excludes v no)
   (fun v sup no an=>SchemaMixedFullAnchor.excludes v sup no an) h hd hb f order ident V
end Fano.Holes.Physical.Positive22
end
section
namespace Fano.Holes.Physical.Short3
section
open Finset Selective Selective.Five ZeroCheck
structure Entry where
 d:Rq
 hit:Nat
 deriving Inhabited
structure Group where
 e:Nat
 p:F0
 ids:List Nat
 deriving Inhabited
def pool:Array Entry:=#[⟨⟨4,2,0,8713⟩,14⟩,⟨⟨4,2,0,12353⟩,14⟩,⟨⟨5,2,0,12353⟩,14⟩,⟨⟨4,2,1,1290⟩,13⟩,⟨⟨4,2,1,5186⟩,13⟩,⟨⟨9,2,1,1290⟩,13⟩,⟨⟨9,2,1,5186⟩,13⟩,⟨⟨5,2,2,1220⟩,11⟩,⟨⟨9,2,2,1220⟩,11⟩,⟨⟨3,2,11,2212⟩,3⟩,⟨⟨3,2,11,2338⟩,5⟩,⟨⟨3,2,11,10273⟩,6⟩,⟨⟨3,2,11,10656⟩,7⟩,⟨⟨4,1,0,1⟩,0⟩,⟨⟨5,1,0,2⟩,0⟩,⟨⟨9,1,1,2⟩,0⟩,⟨⟨3,0,0,0⟩,0⟩,⟨⟨4,0,0,0⟩,0⟩,⟨⟨5,0,0,0⟩,0⟩,⟨⟨9,0,0,0⟩,0⟩,⟨⟨6,3,0,8576⟩,0⟩]
def groups:List Group:=[⟨1,6,[2,3,8,9]⟩,⟨1,6,[1,5,7,11]⟩,⟨1,6,[2,6,9,13]⟩,⟨1,6,[1,8,10,14]⟩,⟨1,6,[4,7,11,15]⟩,⟨2,6,[1,7,16]⟩,⟨2,6,[2,3,9]⟩,⟨2,6,[4,7,16]⟩,⟨2,6,[1,6,16]⟩,⟨2,6,[1,11,19]⟩,⟨2,6,[3,12,18]⟩,⟨2,6,[7,9,17]⟩,⟨1,6,[4,7,8,14,15,16]⟩,⟨1,9,[7,15,17,20]⟩,⟨1,9,[0,5,7,20]⟩,⟨1,9,[8,14,17,20]⟩,⟨1,9,[5,13,18,20]⟩,⟨2,9,[7,17,20]⟩,⟨2,9,[3,18,20]⟩,⟨2,9,[0,19,20]⟩,⟨3,6,[1,16]⟩,⟨3,6,[4,16]⟩,⟨3,6,[7,16]⟩,⟨3,6,[9,17]⟩,⟨3,6,[12,17]⟩,⟨3,9,[17,20]⟩]
end
section
open Finset Selective Selective.Five ZeroCheck
abbrev Seat:=F0→Fin 5
def centers:List F0:=[0,1,2,11]
def pts:List F0:=[0,1,2]
def ent (n:Nat):Entry:=pool[n]?.getD default
def want (n:Nat):=vertex true (ent n).d.k
def allow (n:Nat)(z:F0):=no true (ent n).d z
def seat (a b c d:Fin 5)(z:F0):=if z=0 then a else if z=1 then b else if z=2 then c else d
def occupied (o:Seat):=((centers.map o).toFinset.erase 4).card
def safe (o:Seat)(i:F0):Bool:=o i == 4 || (pts.contains i && pts.any (fun j=>j != i && o i == o j))
def ready (o:Seat)(r:Entry):Bool:=
 if r.d.kind=0∨r.d.kind=3 then true else if r.d.kind=1 then safe o r.d.i && safe o (Fin.ofNat 14 r.d.a)
 else o r.d.i == 4 || (List.finRange 4).any (fun j=>r.hit.testBit j.val && o r.d.i == o (centers.getD j.val 0))
def allowed (o:Seat)(p:F0)(e:Nat)(g:Group):Bool:=
 g.e==e && g.p==p && g.ids.all (fun n=>([p,7,8,13]:List F0).contains (want n) && ready o (ent n))
def probePoint (t:Bool):F0:=if t then 9 else 6
def clash (x y:Nat):=allow x (want y) || allow y (want x)
def Colorable (g : Group) : Prop := ∃ k : Fin g.ids.length → Fin (4-g.e),
  ∀ i j, k i = k j → clash (g.ids.get i) (g.ids.get j) = false
instance (g:Group):Decidable (Colorable g):=by unfold Colorable;infer_instance
def validEnt (n : Nat) : Prop := valid true (ent n).d ∧ ∀ j : Fin 4, (ent n).hit.testBit j.val=true →
  hitBy (centers.getD j.val 0) (fun z => (ent n).d.a.testBit z.val)
local instance (i:F0)(c:Input):Decidable (hitBy i c):=by unfold hitBy;infer_instance
instance (n:Nat):Decidable (validEnt n):=by unfold validEnt;infer_instance
def guardEntry (n:Nat):Prop:=if (ent n).d.kind=3 then want n=9 ∧ ∀z:F0,allow n z=true→z∈([7,8,13]:List F0) else validEnt n
instance (n:Nat):Decidable (guardEntry n):=by unfold guardEntry; split <;> infer_instance
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem entries_ok:groups.all (fun g=>g.ids.all (fun n=>decide (guardEntry n)))=true:=by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem onlyAnchor:groups.all (fun g => g.ids.all (fun n => decide ((ent n).d.kind=3 → g.p=9)))=true:=by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem none_colorable:groups.all (fun g=>decide (¬ Colorable g))=true:=by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem covers : ∀a b c d : Fin 5, ∀ t : Bool, ∀ e : Fin 4,
  e.val≠0 → occupied (seat a b c d)≤e.val → groups.any (allowed (seat a b c d) (probePoint t) e.val)=true := by decide +kernel
def nonblank (s:Sign):Finset (Fin 4):=univ.filter (fun f => ∃z:F0,s f z=true)
set_option maxHeartbeats 0 in
theorem exclusion (o : Seat) (s : Sign) {e : Fin 4} (nonzero : e.val≠0)
  (budget : (nonblank s).card≤4-e.val) (seats : occupied o≤e.val)
  (canonical : o=seat (o 0) (o 1) (o 2) (o 11))
  (base : ∀ z∈([7,8,13] : List F0), active s z)
  (available : ∀ n, (ent n).d.kind≠3 → validEnt n → ready o (ent n)=true → active s (want n) → ∃ f, meets true s (ent n).d f)
  (t : Bool) : ¬ (if t then ∃f,s f 9=true ∧ ∀z∈([7,8,13]:List F0),s f z=false else active s 6) := by
 classical
 intro yes
 have cov := covers (o 0) (o 1) (o 2) (o 11) t e nonzero (canonical ▸ seats)
 rw [←canonical] at cov
 obtain ⟨g,gmem,good⟩ := List.any_eq_true.mp cov
 obtain ⟨geg,every⟩ := Bool.and_eq_true_iff.mp good
 obtain ⟨ge,which⟩ := Bool.and_eq_true_iff.mp geg
 have geq : g.e=e.val := beq_iff_eq.mp ge
 have validRows := List.all_eq_true.mp entries_ok g gmem
 have real (i : Fin g.ids.length) : ∃ f, meets true s (ent (g.ids.get i)).d f := by
  have gi := List.get_mem g.ids i
  obtain ⟨member,next⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp every _ gi)
  have valid := of_decide_eq_true (List.all_eq_true.mp validRows _ gi)
  change guardEntry (g.ids.get i) at valid
  by_cases spec:(ent (g.ids.get i)).d.kind=3
  ·obtain ⟨who,ban⟩ : want (g.ids.get i)=9 ∧ ∀z:F0,allow (g.ids.get i) z=true → z∈([7,8,13]:List F0) := (if_pos spec).mp valid
   have val := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp onlyAnchor g gmem) _ gi) spec
   have ge : g.p=probePoint t := beq_iff_eq.mp which
   have select : t=true := by
    cases t with
    | true => rfl
    | false => exact False.elim ((show (6:F0)≠9 by decide) (ge.symm.trans val))
   simp only [select,↓reduceIte] at yes
   obtain ⟨j,on,none⟩:=yes
   refine ⟨j,?_,fun z hz => none z (ban z hz)⟩
   change s j (want (g.ids.get i))=true
   exact who.symm ▸ on
  ·apply available _ spec ((if_neg spec).mp valid) next
   rcases List.mem_cons.mp (List.contains_iff_mem.mp member) with x|x
   ·rw [x]; cases t
    ·exact yes
    ·obtain ⟨j,h,_⟩:=yes; exact ⟨j,h⟩
   ·exact base _ x
 choose f hf using real
 have nonempty (i : Fin g.ids.length) : f i∈nonblank s := mem_filter.mpr ⟨mem_univ _,_,(hf i).1⟩
 have le : Fintype.card {x // x∈nonblank s} ≤ 4-g.e := by simpa [geq] using budget
 let k (i : Fin g.ids.length) := Fin.castLE le ((Fintype.equivFin {x // x∈nonblank s}) ⟨f i,nonempty i⟩)
 apply of_decide_eq_true (List.all_eq_true.mp none_colorable g gmem) ⟨k,?_⟩
 intro i j same
 have eq : f i = f j := by
  have fk : (Fintype.equivFin {x // x∈nonblank s}) ⟨f i,nonempty i⟩ = (Fintype.equivFin {x // x∈nonblank s}) ⟨f j,nonempty j⟩ := Fin.ext (show (k i).val=(k j).val from congrArg Fin.val same)
  have a := (Fintype.equivFin {x // x∈nonblank s}).injective fk
  exact congrArg Subtype.val a
 apply Bool.eq_false_iff.mpr
 intro hit
 exact disjoint_meets (hf i) (hf j) hit eq
end
section
open Finset Selective Selective.Five ZeroCheck
local instance (i j:F0):Decidable (aH i j):=decidable_of_iff _ (aK i j)
set_option maxHeartbeats 0 in
theorem pointCommon: ∀i j:F0,i∈pts→j∈pts→i≠j → ∃n:F0,aH i n∧aH j n:=by decide +kernel
variable {D:aJ}(h:a9 14 D)(hD:be D){b:F0→Nat}(hb:dz 14 D b)
variable (pos:Ticket D b≃Fin 4) (ord:Ordering pos)
structure ProfileModel (s : Sign) (E : Nat) (o : Seat) : Prop where
 budget : (nonblank s).card≤4-E
 seats : occupied o≤E
 canonical : o=seat (o 0) (o 1) (o 2) (o 11)
 base : ∀ z∈([7,8,13] : List F0), active s z
 available : ∀ n, (ent n).d.kind≠3 → validEnt n → ready o (ent n)=true → active s (want n) → ∃ f, meets true s (ent n).d f
include hD ord in
set_option maxHeartbeats 0 in
theorem profileModel {E:Nat} (V:Valid (family true) E (compile h hb pos))
  (inc:family true ⊆ aN 14 D) : ∃o,ProfileModel (singletonAt (compile h hb pos)) E o := by
 classical
 let T:=compile h hb pos
 let s:=singletonAt T
 let atI (v:F0):=T.host (Fin.castAdd 4 v,0)
 let o:=seat (atI 0) (atI 1) (atI 2) (atI 11)
 have actual (i:F0) (hi:i∈family true) : o i=atI i := by
  simp [family] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> rfl
 have same (i j:F0) (hi:i∈family true) (hj:j∈family true) (eq:o i=o j) : whereRaw T i=whereRaw T j := by
  rw [actual i hi,actual j hj] at eq
  exact congrArg Fin.val eq
 have out (i:F0) (hi:i∈family true) (eq:o i=4) : whereRaw T i=4 := by
  rw [actual i hi] at eq
  exact congrArg Fin.val eq
 have cpt : ∀i:F0, i∈pts → i∈family true := by decide +kernel
 have ctr : ∀ j:Fin 4, centers.getD j.val 0∈family true := by decide +kernel
 have saf (i:F0) (hi:i∈family true) (hh:safe o i=true) : knownSafe T (aN 14 D) i := by
  rcases Bool.or_eq_true_iff.mp hh with root|other
  ·exact Or.inl (out _ hi (beq_iff_eq.mp root))
  ·obtain ⟨ip,who⟩:=Bool.and_eq_true_iff.mp other
   obtain ⟨j,jp,k⟩:=List.any_eq_true.mp who
   obtain ⟨ne,eq⟩:=Bool.and_eq_true_iff.mp k
   have gap : i≠j := fun a=>by simp [a] at ne
   obtain ⟨n,a,d⟩:=pointCommon i j (List.contains_iff_mem.mp ip) jp gap
   exact Or.inr ⟨j,inc (cpt j jp),n,gap,a,d,(same i j hi (cpt j jp) (beq_iff_eq.mp eq)).symm⟩
 let blank := univ.filter (fun f:Fin 4 => ∀z:F0,s f z=false)
 have bc : blank.card=E := V.emptyCount
 have complement : nonblank s = univ \ blank := by
  ext f
  simp [nonblank,blank]
 have budget : (nonblank s).card≤4-E := by
  rw [complement,card_sdiff_of_subset (subset_univ _),bc]
  simp
 have occupied_le : occupied o≤E := by
  have sub : (centers.map o).toFinset.erase 4 ⊆ blank.image Fin.castSucc := by
   intro f hf
   obtain ⟨nr,mem⟩:=mem_erase.mp hf
   obtain ⟨i,ic,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp mem)
   have ic' : i∈family true := by simpa [centers,family] using ic
   have lim : (o i).val<4 := by have x:=(o i).isLt;have y:(o i).val≠4:=fun eq => nr (Fin.ext eq);omega
   let j:Fin 4:=⟨_,lim⟩
   have eq:j.castSucc=o i:=Fin.ext rfl
   apply mem_image.mpr ⟨j,?_,eq⟩
   apply mem_filter.mpr ⟨mem_univ _,?_⟩
   intro z
   have empty := (V.located i ic').2.2.2.2 z
   change T.value j.castSucc (singletonTest z)=false
   rw [eq,actual i ic']
   exact empty
  exact (card_le_card sub).trans ((card_image_le).trans bc.le)
 refine ⟨o,budget,occupied_le,by rfl,?_,?_⟩
 ·intro z hz
  simp at hz
  rcases hz with rfl|rfl|rfl
  ·exact (pair_profiles h hD hb pos ord (i:=0) (j:=1) (n:=7) (inc (by decide)) (inc (by decide)) (by decide) (by decide) (by decide)).1
  ·exact (pair_profiles h hD hb pos ord (i:=0) (j:=2) (n:=8) (inc (by decide)) (inc (by decide)) (by decide) (by decide) (by decide)).1
  ·exact (pair_profiles h hD hb pos ord (i:=1) (j:=2) (n:=13) (inc (by decide)) (inc (by decide)) (by decide) (by decide) (by decide)).1
 ·intro n plain ⟨ok,hits⟩ good act
  let a:=(ent n).d
  change valid true a at ok
  unfold valid at ok;dsimp only at ok
  by_cases h0:a.kind=0
  ·obtain ⟨f,yes⟩:=act
   exact ⟨f,yes,by simp [no,show (ent n).d.kind=0 from h0]⟩
  by_cases h1:a.kind=1
  ·simp only [h0,↓reduceIte,h1] at ok
   obtain ⟨ii,jj,ij,ni,nj⟩:=ok
   have guards : safe o a.i=true ∧ safe o (Fin.ofNat 14 a.a)=true := by simp [ready,show (ent n).d.kind=1 from h1] at good; exact good
   obtain ⟨f,yes,only⟩ := (pair_profiles h hD hb pos ord (inc ii) (inc jj) ij ni nj).2.1 (saf _ ii guards.1) (saf _ jj guards.2)
   refine ⟨f,yes,?_⟩
   intro z bad
   simp [no,show (ent n).d.kind=1 from h1] at bad
   exact Bool.eq_false_iff.mpr (fun on=>bad.2 (only z bad.1 on))
  ·simp only [h0,h1,↓reduceIte] at ok
   obtain ⟨ii,ni,negative,ci⟩:=ok
   let c:Input:=fun z=>a.a.testBit z.val
   have gg : o a.i==4 || (List.finRange 4).any (fun j => (ent n).hit.testBit j.val && o a.i==o (centers.getD j.val 0)) := by simpa [ready,plain,show (ent n).d.kind≠0 from h0,show (ent n).d.kind≠1 from h1] using good
   have witness : ∃f,s f (want n)=true ∧ ∀z:F0,c z=true → s f z=false := by
    rcases Bool.or_eq_true_iff.mp gg with root|shared
    ·exact root_comparison_profile h hD hb pos ord (inc ii) ni (out _ ii (beq_iff_eq.mp root)) c negative ci act
    ·obtain ⟨j,_,facts⟩:=List.any_eq_true.mp shared
     obtain ⟨hit,eq⟩:=Bool.and_eq_true_iff.mp facts
     exact shared_comparison_profile h hD hb pos ord (inc ii) (inc (ctr j)) ni (same _ _ ii (ctr j) (beq_iff_eq.mp eq)) c negative ci (hits j hit) act
   obtain ⟨f,yes,off⟩:=witness
   exact ⟨f,yes,by simpa [no,show (ent n).d.kind≠0 from h0,show (ent n).d.kind≠1 from h1,c] using off⟩
end
section
open Finset Selective Selective.Five ZeroCheck
def ThreeOneEndpoint:Prop:=∀ {E:Nat}{T:Tables 4},Valid (family true) E T →
 (∀ z∈([7,8,13]:List F0),∃ f:Fin 4,singletonAt T f z=true) →
 (∀ z∈([6]:List F0),∀ f:Fin 4,singletonAt T f z=false) →
 (∀ (f:Fin 4)(z:F0),z∈([9]:List F0)→singletonAt T f z=true →
  ∃ n∈([7,8,13]:List F0),singletonAt T f n=true)→False
theorem closedThreeOnePositive (endpoint : ThreeOneEndpoint) {D:aJ} (h:a9 14 D) (hD:be D)
  (size:D.length=27) (id:aN 14 D=family true) (positive:0<bu 14 D) : False := by
 obtain ⟨b,hb⟩:=dB bn h.1 (bl hD)
 obtain ⟨pos,ord⟩:=ordered_features h size hb
 have count:(aN 14 D).card=4 := by rw[id];decide
 let f:=pos.trans (finCongr count)
 have order:Ordering f:=fun u v=>ord u v
 have V:=validFor h hD hb f order
 rw[id] at V
 have inc:family true ⊆ aN 14 D := id ▸ Subset.rfl
 obtain ⟨o,M⟩:=profileModel h hD hb f order V inc
 obtain ⟨activeF,on⟩:=M.base 7 (by decide)
 have mem : activeF∈nonblank (singletonAt (compile h hb f)) := mem_filter.mpr ⟨mem_univ _,7,on⟩
 have npos := Finset.card_pos.mpr ⟨activeF,mem⟩
 have limit:=M.budget
 apply endpoint V M.base
 ·intro z hz j
  have eq:z=6 := by simpa using hz
  subst z
  exact Bool.eq_false_iff.mpr (fun on=>exclusion o _ (e:=⟨bu 14 D,by omega⟩) (Nat.ne_of_gt positive)
   M.budget M.seats M.canonical M.base M.available false ⟨j,on⟩)
 ·intro j z hz on
  have eq:z=9:=by simpa using hz
  subst z
  by_contra missing
  apply exclusion o _ (e:=⟨bu 14 D,by omega⟩) (Nat.ne_of_gt positive) M.budget M.seats M.canonical M.base M.available true
  exact ⟨j,on,fun x hx=>Bool.eq_false_iff.mpr (fun yes=>missing ⟨x,hx,yes⟩)⟩
end
end Fano.Holes.Physical.Short3
end
section
namespace SchemaQ4PlusDense
open Fano Fano.Holes Fano.Holes.Slots
noncomputable section
def S:Finset F0:={0,1,2,11}
open LRAT Replay
def schemaDeltas:List Nat:=SchemaCatalog1.atCase 8
def guide:=readPlans 775 (Packing.replayData (Packing.decode [0,0,13,0,0,0,5,0,1,29,21,11,3] [0xe4f1f3e37bedc58fd64731f79dd2,
0xfb5de751c3becfdffa7eff078,
0x7e7dd3fc56357a068e1f78efc75e,
0xe278ef8c9e9f1dff64fcc76f1d,
0x70e90fe6f8e333edfdcdb2bb1f,
0x3cefbdefcf3dffa3f71fdf04,
0x35defd3aac7f86effe0ffc73f,
0x7e0c6dfc78f1dff70c2bf1eef89,
0x3dee1c7bc1ad6c023d841af4ee3560f24,
0x9ff66fc1ffd5feaa32e21e708d463,
0x3f23ff4eaf83e77ffabff1ff,
0x137127f7e3f15d3ef181d5f7ccda,
0x10eaa]) (Packing.decode [0,0,18,0,20,0,0,691,319,12,0,14,0,0,10,0,191,0,0,0,4,8,6,181,16] [0x25c2f8736ab2efa5714bef75f1b00722c0710af83e23faea51f11f4bc4ebb5c086350f77ab0b08f88ce7cf26a4294812310bceef5616119b8d3a90a52acd11748529024b71ddc87b53,
0x3e7af9636ee68b290333f22e17c71890710dce33434be39eaf964bc4e96ceedda3f67a99dfc1ee16a02be09b1f221e70040873778d0294873848ebe591f8df1fcf61d3d3ea4294812,
0xaecf9939c6dbb17bd9f6bf9f3f58e0138a696f59e51691c94495493c69f1e5bcfabcdd99743965c2f843738cd0d2f8e7a0eb3c12a2cb76fe7be6ed7cb688a85265dfdb89a2c1b2,
0x28b48e4468e4d29e4ba4d2ed3cf2e28d4994a94581ad0dced3df9beadc5e5bdc7e6a6fa77f9af886c32f0f20fa47d0cef4d27969bdfaf6c01c8b2b60e2189f1f0f8f0fb5c085f7af1d,
0x23800d0acef69375e77b4dce5be6dbc700100500944a3f23c7e3daff390e388fbbc1696cf5d0669b647d877c71d47f8e77b1ecfedd2956689efc6c8b4f6b34593611b2f5e77bba68,
0x12dd3a5adf8e326be7863288298eb6d36ac3b25c810f1561e126db441d25192d8d82d9eae8de9f5f422440b4a03e3fbe3e48f2c5aeb26384df8f123adbada9a08ed9f73cca6c3aec,
0x8ebead8d6a14764bbddf693e9404d236951271edf48573e285529a21d11f95c0fa64dee6833435b26440111bcfd3f8ebdf4c66a6171efcd19ba20791510f09b561e159b00722c8d28f2,
0x1397147fbf333434bdf7b5b8f6dbbe839666b00237395800eae2b0f77e6fabe73a80fa1ba3bda544bc7bbd97051db3eaf2fea368b5df7b71e7175ab50a7da7dbbe97df,
0x1a5539523e950ec66b621d9e3a0eb3c77cd741db9fc74d2c0d4ef69ec8f691e0e4d647d2f14a1a0c3be3f9d86814a43f3b34edb8d057f9dac343f87001354da1b9da7c7512,
0x3a22983b1a427be3990661306b43c6324233123a72f35e8d43ddc4cb4418a47c6626869c86aa0019bb3a20c528953942abd5eaa23c6754d233bc48b68392bea4de65bc60e23cf48f,
0x25bf1fdfb3d4c1d65e47dff1fcf59a5a25ba5c2b78f12c3d9e03be33707a7abc87bb8996888f8eb2fbeb6f8cd88d40f27c3f2bc7f339115390d5400337674417217a1c28f195400084e117ab6484,
0x2f2fa682e7c599757a2c535b2141291a93294293cf2fab02a8f194db0cbc28a1cb539c365b74be151a9329e5f53cab2e9f4397bbe888f99c66875cd43ddc4cb4447ee719a1e38991,
0x2bb1e32d89e]) (Packing.decode [0,0,0,8,10,0,20,16,0,0,4,0,14,12,0,6,18] [0x60e5b6cd300af4ac526459b53e8b5610b25bf59f143ed80d6adcb392ec026959566eaa8b335662347fde95078d08b6e8af51a4d0ef40124c2045b123,
0xbb773ebfee0d87cd47a7fda4744e8b7769a356a8c6de1009e59ca3cb4b0009a8d7ce89f1398de1fcc0df73a066acf6dcb7b5e0f4e5e2b38358c528197a6468fa269,
0xe07bffb1879075513a3f21140f43c5f83c7caaa34e2e2bcc61f8c2f84f770fb38d269e5fbbda0c0379dc795f23aff4177beebdaf9d7788b184f41e5b9b508bf1064a17,
0x2f14ec537321b892db89b282e6e912544cc4c0a796c4164a78262f89253e928914b21077435fcdc92306df6b8bf7242254bad25017fe2434b1f20fe3df0c3182d3809da7,
0x50981217f27e21ee1b]) (Packing.decode [0,0,0,16,20,18,0,0,10,4,0,0,12,0,14,8,6] [0x1d571cf8bd64c481be776f3bf40d8747af4f7cce58a15ad4e118d205d594d0a1])) []
def legalRows:=(valueRules [6] [9] [7,8,13] (requireSupports [7,8,13] (parseTheory (q:=4) S schemaDeltas)))
def index:=MixedAtomRank.localIndex legalRows
def formula:=StaticSorted.formula (MixedAtomRank.atomKey index) (MixedAtomRank.number index) legalRows
def watchBits:Nat:=0x3fffc3fff7f5d6aaaaaaaaaaaaaaaaab57e6555d67fd7f5597565df5955dbfbeff9249bbefabfffffbbbabfaaafeaa6abdffbfeffebabaebeabeefebebc9aaf6af7ebaaaaa91a61a49349b4d26feb95cb4cb509b6da4eaed5d757449ecd34debaeaabbbbbb9fbaababaaabea6bdaaaaeeaabfffbaaaaaaabeebdbf6132f6bb5590c3ee696cd3cdfeaaaadb6d30cbaabaabfaaaabefbd88b49ecfe3f9dfbe792f927125566aaabd93dfbfbeb933f1b777df55a949eb66aaeaa669d1d4dbfaaafaafaffffff191ffa9f4fcfbb57a1007069fb48dd553f7501876fab7bbbd0dbe8185fffb835db6cccfba8bab108344692b8134ee051a4d2ff51072bb3e79efb386acaecf554fb52bbf8fbeb5e6a7fefefff7ffe071ef4b9d55ff7cc6fe9a355440dddcd555fdf5a7fe3ecaffffe71f5eeaa57dfffbeddd4ea53ffaca953cac39c1dfe8ea939f34001f03829f48c08612ab4fcd5555574faffffffeabff55d0805f9d3a04f507fbfdbeaafddfebdfbefff63a4d1ed5fd7ffbce6e8101f3b3ab676bb7b5b8763a48c12a397fffa3e639f809432aedbdabcf36f7fbeef7957edb00577bde5e53a68167f6aabb69bf7d5575cdd5b7f35cf355535755e065eff380e964fffdde5dac44bfb7efb79efa2db7bfe75e6aa6b9aaaafabeae1400566a08029313c3faa7bbb31bc9af68caeba5a6fd5e3b2fe
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem impossible (w : Atom 4 → Bool) (hv : ∀ s : Schema 4, schemaOK S s = true → ∃p∈schemaClause S s,w p.2=p.1) (support : ∀x∈([7,8,13] : List F0),∃ f : Fin 4,w (.value f.castSucc (singletonTest x))=true) (no : ∀z∈([6]:List F0),∀f:Fin 4,w (.value f.castSucc (singletonTest z))=false) (anch : ∀(f:Fin 4)(z:F0),z∈([9]:List F0) → w (.value f.castSucc (singletonTest z))=true → ∃x∈([7,8,13]:List F0),w (.value f.castSucc (singletonTest x))=true) : False := by
  apply watchCheck_sound (w:=watchBits) (p:=guide) (F:=formula) (by decide +kernel)
  apply StaticSorted.formula_sat (by decide) w
  exact (valueRules_sat _ _ _ _ (requireSupports_sat _ (parseTheory_sat schemaDeltas hv) support) no anch)
theorem excludes {E}{T:Tables 4}(V:Valid S E T)(sup: ∀x∈([7,8,13]:List F0),∃ f:Fin 4,T.value f.castSucc (singletonTest x)=true)(no: ∀z∈([6]:List F0),∀f:Fin 4,T.value f.castSucc (singletonTest z)=false)(anch: ∀(f:Fin 4)(z:F0),z∈([9]:List F0)→T.value f.castSucc (singletonTest z)=true → ∃x∈([7,8,13]:List F0),T.value f.castSucc (singletonTest x)=true):False:=
 impossible _ (tableSchema V (Or.inr (by decide +kernel))) sup no anch
end
end SchemaQ4PlusDense
end
section
namespace Fano.Holes.Physical.Short3
open ZeroCheck
theorem threeOneClosed {D:aJ}(h:a9 14 D)(hD:be D)(size:D.length=27)(id:aN 14 D=family true):False:=by
 by_cases zero:bu 14 D=0
 ·exact closedThreeOneZero h hD size id zero
 ·apply closedThreeOnePositive (fun V sup no anchor=>SchemaQ4PlusDense.excludes V sup no anchor) h hD size id (Nat.pos_of_ne_zero zero)
end Fano.Holes.Physical.Short3
end
section
namespace Fano.Holes.PencilSym
open Finset
def iv (k:Fin 4)(x:Fin 14):Fin 14:=
  (([[1,0,2,3,6,5,4,7,13,10,9,11,12,8],[0,3,2,1,5,4,6,7,8,11,10,9,13,12],[0,1,4,3,2,6,5,7,10,9,8,12,11,13],[0,1,6,3,5,4,2,7,8,13,10,12,11,9]]:List (List (Fin 14))).getD k.val []).getD x.val 0
def ie (k:Fin 4)(x:Fin 21):Fin 21:=
  (([[3,5,4,0,2,1,8,7,6,9,10,11,19,20,18,16,15,17,14,12,13],[0,1,2,9,10,11,6,8,7,3,4,5,16,15,17,13,12,14,18,20,19],[0,2,1,3,4,5,12,13,14,9,11,10,6,7,8,19,18,20,16,15,17],[0,1,2,3,5,4,18,20,19,9,11,10,16,17,15,14,12,13,6,8,7]]:List (List (Fin 21))).getD k.val []).getD x.val 0
def ir (k:Fin 4)(a:Fin 35):Fin 35:=if h:a.val<21 then flagRow (ie k ⟨a.val,h⟩) else
  ⟨21+(iv k ⟨a.val-21,by have:=a.isLt;omega⟩).val,by have:=(iv k ⟨a.val-21,by have:=a.isLt;omega⟩).isLt;omega⟩
def ic (k:Fin 4)(a:Fin 56):Fin 56:=if h:a.val<21 then criticalTest (ie k ⟨a.val,h⟩) else
  if h2:a.val<35 then singletonTest (iv k ⟨a.val-21,by omega⟩) else flagTest (ie k ⟨a.val-35,by have:=a.isLt;omega⟩)
set_option maxHeartbeats 0 in
theorem ivInv:∀k x,iv k (iv k x)=x:=by decide +kernel
set_option maxHeartbeats 0 in
theorem keepAdj:∀k x y,aQ (iv k x) (iv k y)=aQ x y:=by decide +kernel
set_option maxHeartbeats 0 in
theorem edge_laws:∀k a,(ends (ie k a)).1=iv k (ends a).1∧(ends (ie k a)).2=iv k (ends a).2 ∧
 ic k (flagTest a)=flagTest (ie k a):=by decide +kernel
set_option maxHeartbeats 0 in
theorem toCrit:∀k a,ic k (criticalTest a)=criticalTest (ie k a):=by decide +kernel
set_option maxHeartbeats 0 in
theorem toSingle:∀k a,ic k (singletonTest a)=singletonTest (iv k a):=by decide +kernel
set_option maxHeartbeats 0 in
theorem tests (k:Fin 4)(a:Fin 56)(x:F0):testInput (ic k a) (iv k x)=testInput a x:=by
 have casesA:∀a:Fin 56,(∃e,a=criticalTest e) ∨ (∃v,a=singletonTest v) ∨ ∃e,a=flagTest e:=by decide +kernel
 have inj:Function.Injective (iv k):=fun _ _ eq=>(ivInv k _).symm.trans ((congrArg (iv k) eq).trans (ivInv k _))
 rcases casesA a with ⟨e,rfl⟩|⟨v,rfl⟩|⟨e,rfl⟩
 ·simp only [toCrit,test_critical,critical,(edge_laws k e).1,(edge_laws k e).2.1,keepAdj,ne_eq,inj.eq_iff]
 ·simp only [toSingle,test_single,single,inj.eq_iff]
 ·simp only [(edge_laws k e).2.2,test_flag,aL,(edge_laws k e).1,(edge_laws k e).2.1,inj.eq_iff]
def perm (k:Fin 4):Relabel where
 v:=iv k
 bij:=⟨fun _ _ eq=>(ivInv k _).symm.trans ((congrArg (iv k) eq).trans (ivInv k _)),fun x=>⟨iv k x,ivInv k x⟩⟩
 e:=ie k
 r:=ir k
 c:=ic k
 tests:=tests k
 singles:=toSingle k
 rows:=by
  have H:∀k a,ic k (rowTest a)=rowTest (ir k a):=by decide +kernel
  exact H k
 outs:=by
  have H:∀k a,decide (35≤(ic k a).val)=decide (35≤a.val):=by decide +kernel
  exact H k
 flags:=by
  have H:∀k a,ir k (flagRow a)=flagRow (ie k a):=by decide +kernel
  exact H k
 crits:=toCrit k
 endsMap:=by intro a x inc;simpa only [(edge_laws k a).1,(edge_laws k a).2.1] using inc.imp (congrArg (iv k)) (congrArg (iv k))
 adj:=by intro x y h;rw[keepAdj];exact h
def I:S0:={0,1,3}
set_option maxHeartbeats 0 in
theorem preserves:∀k x,x∈I→iv k x∈I:=by decide +kernel
set_option maxHeartbeats 0 in
theorem fixed:∀k,iv k 7=7:=by decide +kernel
end Fano.Holes.PencilSym
end
section
namespace Fano.Holes.Physical.PencilShape
section
open Finset Selective Five
abbrev Three:=Fin 3
def center:Three→F0:=![0,1,3]
abbrev line (point:Bool)(i:Three):Prop:=point=false∨i≠2
def cut (v:F0)(z:F0):Bool:=z==v || (decide (7≤z.val) && !(aQ v z))
def points (z:F0):Bool:=decide (z.val<7)
abbrev usable (n:F0)(i:Three):Prop:=aQ (center i) n=true∧n≠7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geom : (∀i:Three,cut (center i) (center i)=true ∧ points (center i)=true) ∧
 (∀i j:Three,i≠j→∃u:F0,aQ (center j) u=true ∧ cut (center i) u=true) ∧
 (∀i j:Three,i≠j→∀u:F0,usable u j→cut (center i) u=true) ∧
 (∀i:Three,∀a b:F0,aQ a b=true→cut (center i) a=true→cut (center i) b=false) ∧
 (∀a b:F0,aQ a b=true→points a=true→points b=false):=by decide +kernel
def pick {α:Type}(x y z:α)(i:Three):α:=if i=0 then x else if i=1 then y else z
theorem picked {α:Type}(g:Three→α):pick (g 0) (g 1) (g 2)=g:=by funext i;fin_cases i <;> rfl
def bits (s:Three→Bool):Fin 8:=⟨(s 0).toNat+2*(s 1).toNat+4*(s 2).toNat,by
 cases s 0 <;> cases s 1 <;> cases s 2 <;> decide⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bitOk (s:Three→Bool)(f:Three):(bits s).val.testBit f.val=s f:=by
 have law:∀(a b c:Bool)(f:Three),(bits (pick a b c)).val.testBit f.val=pick a b c f:=by decide +kernel
 simpa only [picked] using law (s 0) (s 1) (s 2) f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem numImpossible: ∀(point:Bool)(hub:Three)(x y z:Fin 8),
 let m (f i:Three):=(pick x y z i).val.testBit f.val
 (∀k,m hub k=false)→(∀k,∃f,m f k=true) →
 ∀a b c:Fin 4,let o:=pick a b c
 (∀i f,o i=f.castSucc→f≠hub ∧ ∀k,m f k=false) →
 (∀i,line point i→(o i=3 ∨ ∃j,j≠i∧o i=o j) →
  ∃f,m f i=true ∧ ∀j,j≠i→line point j→m f j=false) →
 (∀i,i≠2→point=true→ o i=3→∃f,m f i=true∧m f 2=false)→False:=by dsimp only;decide +kernel
theorem impossible (point:Bool)(hub:Three)(m:Three→Three→Bool)
 (p:∀k,m hub k=false)(q:∀k,∃f,m f k=true)(o:Three→Fin 4):
 (∀i f,o i=f.castSucc→f≠hub ∧ ∀k,m f k=false) →
 (∀i,line point i→(o i=3 ∨ ∃j,j≠i ∧ o i=o j) →
  ∃f,m f i=true ∧ ∀j,j≠i→line point j→m f j=false) →
 (∀i,i≠2→point=true→ o i=3→∃f,m f i=true ∧ m f 2=false) → False:=by
 let b (i:Three):=bits (fun f=>m f i)
 have eq (i f:Three):(pick (b 0) (b 1) (b 2) i).val.testBit f.val=m f i:=by
  rw [picked b];exact bitOk _ _
 have oe(i:Three):pick (o 0) (o 1) (o 2) i=o i:=by fin_cases i <;> rfl
 simpa only [eq,oe] using numImpossible point hub (b 0) (b 1) (b 2)
  (by simpa only [eq] using p) (by simpa only [eq] using q) (o 0) (o 1) (o 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem noThree {D:aJ}(h:a9 14 D)(hd:be D){b:F0→Nat}(hb:dz 14 D b)
  (pos:Ticket D b≃Three)(ord:Ordering pos){E:Nat}(V:Valid ({0,1,3}:S0) E (compile h hb pos))
  (inc:({0,1,3}:S0)⊆aN 14 D)(hub:Three)(hot:singletonAt (compile h hb pos) hub 7=true)
  (pure:∀z:F0,z≠7→singletonAt (compile h hb pos) hub z=false)
  (point:Bool)(c:Three→Three)(distinct:Function.Injective c)(n:Three→F0)
  (lines:∀i,line point i→usable (n i) (c i))
  (pnt:point=true→points (n 2)=true)(non:∀i,n i≠7)
  (on:∀i,∃f,singletonAt (compile h hb pos) f (n i)=true):False:=by
 let T:=compile h hb pos
 let s:=singletonAt T
 let v (i:Three):F0:=center (c i)
 let o (i:Three):Fin 4:=T.host (Fin.castAdd 3 (v i),0)
 have iv (i:Three):v i∈({0,1,3}:S0):=by
  have all:∀k:Three,center k∈({0,1,3}:S0):=by decide +kernel
  exact all (c i)
 have neg {x:Input}(off:∀a b:F0,aQ a b=true→x a=true→x b=false):¬eA x:=by
  intro yes;obtain ⟨a,b,e,aa,bb⟩:=(f5 x).mp yes
  have bad:=off a b ((aK ..).mpr e) aa;rw [bb] at bad;contradiction
 apply impossible point hub (fun f i=>s f (n i)) (fun i=>pure _ (non i)) on o
 ·intro i f eq
  have empty (z:F0):s f z=false:=by
   change T.value f.castSucc _=false;rw [←eq];exact (V.located _ (iv i)).2.2.2.2 z
  exact ⟨fun e=>by subst f;have bad:=empty 7;change s hub 7=true at hot;rw [hot] at bad;contradiction,fun k=>empty _⟩
 ·intro i li ready
  have edge: aH (v i) (n i):=(aK ..).mp (lines i li).1
  have ind:=neg (geom.2.2.2.1 (c i))
  have positive:∃f,s f (n i)=true ∧ ∀z:F0,cut (v i) z=true→s f z=false:=by
   rcases ready with root|⟨j,ji,slot⟩
   ·exact root_comparison_profile h hd hb pos ord (inc (iv i)) edge (congrArg Fin.val root) _ ind (geom.1 (c i)).1 (on i)
   obtain ⟨u,ju,cu⟩:=geom.2.1 (c i) (c j) (fun eq=>ji (distinct eq).symm)
   exact shared_comparison_profile h hd hb pos ord (inc (iv i)) (inc (iv j)) edge (congrArg Fin.val slot) _ ind
    (geom.1 (c i)).1 ⟨u,(aK ..).mp ju,cu⟩ (on i)
  obtain ⟨f,yes,off⟩:=positive
  exact ⟨f,yes,fun j ji lj=>off _ (geom.2.2.1 (c i) (c j) (fun eq=>ji (distinct eq).symm) _ (lines j lj))⟩
 ·intro i ni pt root
  have edge:aH (v i) (n i):=(aK ..).mp (lines i (.inr ni)).1
  obtain ⟨f,yes,off⟩:=root_comparison_profile h hd hb pos ord (inc (iv i)) edge (congrArg Fin.val root)
   points (neg geom.2.2.2.2) (geom.1 (c i)).2 (on i)
  exact ⟨f,yes,off _ (pnt pt)⟩
end
section
open Finset Selective
abbrev Any (T:Tables 3)(z:F0):Prop:=∃f,singletonAt T f z=true
abbrev Group (T:Tables 3)(i:Three):Prop:=∃z,usable z i∧Any T z
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem domainOr {D:aJ}(h:a9 14 D)(hd:be D){b:F0→Nat}(hb:dz 14 D b)
  (pos:Ticket D b≃Three)(ord:Ordering pos){E:Nat}(V:Valid ({0,1,3}:S0) E (compile h hb pos))
  (inc:({0,1,3}:S0)⊆aN 14 D)(hub:Three)(hot:singletonAt (compile h hb pos) hub 7=true)
  (pure:∀z:F0,z≠7→singletonAt (compile h hb pos) hub z=false):
  let T:=compile h hb pos
  (∃i:Three,∀j:Three,j≠i→¬Group T j) ∨
  (∃i:Three,¬Group T i ∧ ∀z:F0,points z=true→¬Any T z):=by
 classical
 let T:=compile h hb pos
 change (∃i:Three,∀j:Three,j≠i→¬Group T j) ∨ (∃i:Three,¬Group T i ∧ ∀z:F0,points z=true→¬Any T z)
 by_cases single:∃i:Three,∀j:Three,j≠i→¬Group T j
 ·exact .inl single
 right
 have miss:∃i:Three,¬Group T i:=by
  by_contra bad
  have all:∀i:Three,Group T i:=fun i=>Classical.byContradiction (fun no=>bad ⟨i,no⟩)
  choose n use act using all
  exact noThree h hd hb pos ord V inc hub hot pure false id (fun _ _ e=>e) n (fun i _=>use i)
   (by intro e;contradiction) (fun i=>(use i).2) act
 obtain ⟨i,mi⟩:=miss
 refine ⟨i,mi,?_⟩
 intro z pz active
 obtain ⟨i,j,ne,ai,aj⟩:∃i j:Three,i≠j ∧ Group T i ∧ Group T j:=by
  by_contra bad
  by_cases none:∃i,Group T i
  ·obtain ⟨a,ag⟩:=none;exact single ⟨a,fun v va ga=>bad ⟨v,a,va,ga,ag⟩⟩
  ·exact single ⟨0,fun v _ vg=>none ⟨v,vg⟩⟩
 obtain ⟨x,xu,ax⟩:=ai;obtain ⟨y,yu,ay⟩:=aj
 have complete:∀a b:Three,a≠b→∃c:Three,Function.Injective (pick a b c):=by
  unfold Function.Injective;decide +kernel
 obtain ⟨k,ci⟩:=complete i j ne
 apply noThree h hd hb pos ord V inc hub hot pure true (pick i j k) ci (pick x y z)
 ·intro r lr;fin_cases r
  ·exact xu
  ·exact yu
  ·simp [line] at lr
 ·exact fun _=>pz
 ·intro r;fin_cases r
  ·exact xu.2
  ·exact yu.2
  ·intro eq;change z=7 at eq;rw [eq] at pz;contradiction
 ·intro r;fin_cases r
  ·exact ax
  ·exact ay
  ·exact active
end
namespace Tight
open Finset PencilSym
def banned (b:Bool):List F0:=if b then [2,4,5,6,9,13] else [9,11,12]
def moved (a b c:Fin 4)(x:F0):F0:=PencilSym.iv a (PencilSym.iv b (PencilSym.iv c x))
theorem normalizeA: ∀(i:Three)(y:F0),points y=true→y∉I→∃a b c:Fin 4,moved a b c 2=y ∧
 ∀z∈banned false,∃j:Three,j≠i∧usable (moved a b c z) j:=by
 set_option synthInstance.maxSize 1024 in decide +kernel
theorem normalizeB: ∀i:Three,∃a b c:Fin 4,∀z∈banned true,
 points (moved a b c z)=true∨usable (moved a b c z) i:=by
 set_option synthInstance.maxSize 1024 in decide +kernel
theorem close {D:aJ}(h:a9 14 D)(hd:be D){b:F0→Nat}(hb:dz 14 D b)
  (pos:Ticket D b≃Three)(ord:Ordering pos){E:Nat}(V:Valid I E (compile h hb pos))
  (inc:I⊆aN 14 D)(hub:Three)(hot:singletonAt (compile h hb pos) hub 7=true)
  (pure:∀z:F0,z≠7→singletonAt (compile h hb pos) hub z=false)
  (exclude:∀d:Bool,∀U:Tables 3,Valid I E U→Any U 7→(d=false→Any U 2)→(∀z∈banned d,¬Any U z)→False):False:=by
 classical
 let T:=compile h hb pos
 have step (d:Bool)(a b c:Fin 4)(ons:d=false→Any T (moved a b c 2))(quiet:∀z∈banned d,¬Any T (moved a b c z)):False:=by
  let U:=(perm c).pull ((perm b).pull ((perm a).pull T))
  have valid:Valid I E U:=(perm c).valid_pull (preserves c) ((perm b).valid_pull (preserves b) ((perm a).valid_pull (preserves a) V))
  have value (f:Three)(z:F0):singletonAt U f z=singletonAt T f (moved a b c z):=by
   simp only [U,singletonAt,Relabel.pull,(perm c).singles,(perm b).singles,(perm a).singles];rfl
  have act (z:F0):Any U z ↔ Any T (moved a b c z):=exists_congr (fun f=>(value f z) ▸ Iff.rfl)
  apply exclude d U valid ((act 7).mpr ⟨hub,by simpa only [moved,fixed] using hot⟩) (fun x=>(act 2).mpr (ons x))
  exact fun z hz hit=>quiet z hz ((act z).mp hit)
 have dom:=domainOr h hd hb pos ord V inc hub hot pure
 by_cases pts:∃z:F0,points z=true ∧ Any T z
 ·obtain ⟨p,pp,ap⟩:=pts
  have free:p∉I:=by intro mem;obtain ⟨f,y⟩:=ap;have no:=V.noIneligibleSingleton p mem f;change singletonAt T f p=false at no;rw [y] at no;contradiction
  rcases dom with ⟨i,one⟩|⟨_,_,off⟩
  ·obtain ⟨a,b,c,act,other⟩:=normalizeA i p pp free
   apply step false a b c (fun _=>act ▸ ap)
   intro z bz on;obtain ⟨j,ji,u⟩:=other z bz
   exact one j ji ⟨_,u,on⟩
  ·exact off p pp ap
 ·have m:∃i:Three,¬Group T i:=by
   rcases dom with ⟨i,one⟩|⟨i,no,_⟩
   ·have next:∀i:Three,∃j:Three,j≠i:=by decide
    obtain ⟨j,ji⟩:=next i;exact ⟨j,one j ji⟩
   ·exact ⟨i,no⟩
  obtain ⟨i,no⟩:=m
  obtain ⟨a,b,c,others⟩:=normalizeB i
  apply step true a b c (by intro x;contradiction)
  intro z bz on;rcases others z bz with point|line
  ·exact pts ⟨_,point,on⟩
  ·exact no ⟨_,line,on⟩
end Tight
end Fano.Holes.Physical.PencilShape
end
section
namespace PencilGround
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay
noncomputable section
def S:Finset F0:={0,1,3}
def inputs (xs off:List F0)(base:List (List (Fano.Holes.Slots.Literal 3))) :=
  valueRules off [] [] (requireSupports xs base)
def clauses (xs off:List F0)(keys:List Nat)(dirs:Nat):=
 let base:=parseTheory S keys
 internFormula (inputs xs off base) (inputs xs off (exactDefinitions S dirs base))
theorem prove (xs off:List F0)(keys:List Nat)(dirs:Nat)(p:Plan)
  (check:checkPlan (clauses xs off keys dirs) p=true){E:Nat}{T:Tables 3}(V:Valid S E T)
  (support:∀x∈xs,∃f:Fin 3,T.value f.castSucc (singletonTest x)=true)
  (banned:∀x∈off,∀f:Fin 3,T.value f.castSucc (singletonTest x)=false):False:=by
 obtain ⟨w,val,hv⟩:=schema_sound_values V (Or.inr (by decide +kernel))
 apply checkPlan_sound check (internFormula_sat w _ _ ?_)
 apply valueRules_sat _ _ _ _ (requireSupports_sat _ (exactDefinitions_sat dirs _ (parseTheory_sat keys hv) hv) ?_) ?_ (by simp)
 ·intro x hx
  obtain ⟨f,yes⟩:=support x hx
  exact ⟨f,(val _ _).trans yes⟩
 ·exact fun x hx f=>(val _ _).trans (banned x hx f)
end
end PencilGround
namespace PencilDomainBAll
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay
noncomputable section
def keys:List Nat:=SchemaCatalog1.atCase 3
def actions : List Nat :=
  Packing.decode [0,1,0,0,20,0,0,6,0,0,24,4,8,22,0,16,0,14,0,0,10,217,0,18,12] [0x78b1bbe60932c8774fcb1e1b9624bf26c940c99e23e2b935ec2cc127a93ab766ed3da773049d65eb9ab4dc8774fc85755da9496,
0x346f92e4413afeb648525e93d4ad4eb695a4cb28b39af43653d82d3561ef5bfcd67ed05a4b8a9ccad26593966093acccb35f40caf29fa,
0x192f8f0cf753a6ad925c8ea95c98b259ba3dd31cd253bbd747ba43b049bb4168b7517ea54e61dce598255f82ecd7d032bda3253f50d8bf,
0xa7e457e8e9dd9c6e7379f956c92e57925b8bcb65f940ceab935f2fc9b4b6cee97d77d05c572672ccb21dd3f2fb82e96d9afa065e7f5dd74293f6,
0x4a33d7caeed7f15da9fce9a51dda5ffa797ad5fafdcb41747982dca65b53baab930cdcb4b60b92fea93b54e714bf6bd74b609254013e3aa495252873,
0x3079f3ca3bb48525e9fdcbf6af436399a4a5215a9dca93c397edbab0494fd4a60b754cb6a7e43305f179dcd5bedf4ee16932efadcbf69ab3771fdcb,
0x260b459325cee951f8aea97ed24bf754b952d5a72a274ae4cad27dddefa373bb87eb8ff2b5aaaadb43fe8cb975edde8cb4e75b45f9ead4d657755715dba78b2d,
0x2eb68bfa3f9f25cb95a4bdbd5a9f935672c0776cfda0b496079a9f1a996d72e2c9396a6d4d2c2c7b0b91365f916739af02cb4f98d25fd5,
0x1c4ca9c065cc27227b5215a3d7f29ead3f692c8dce6bc493bdb649cb5572669de9ee779ddea]
def needed:List F0:=[7,8,10,11,12]
def banned:List F0:=[6,9]
abbrev S:=PencilGround.S
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 3}(V:Valid S E T)
  (support:∀x∈needed,∃f:Fin 3,T.value f.castSucc (singletonTest x)=true)
  (no:∀z∈banned,∀f:Fin 3,T.value f.castSucc (singletonTest z)=false):False:=
 PencilGround.prove needed banned keys 0x924490410b14432c924b0c34524534514572c924a0814872cb2ca08204124a0834c72cb2cb0c0c92252249492252249496a5b2492490410c31cb2cb2c3002daa2912caa2925248a68a45040924a41229229041229125265040a28a2820894556ca28a08104105618108208205158204928204924a4b155524a28a08244608124904128204925148148124925224a4922096db4994912494492496c924524924924924925144924104124820820828a24a24924924b651224924924920924924824924924904824924124924924924824904924b249249249241249249 (readPlans 252 actions []) (by decide +kernel) V support no
end
end PencilDomainBAll
namespace PencilDomainBMissing
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay
noncomputable section
def keys:List Nat:=SchemaCatalog1.atCase 0
def actions : List Nat :=
  Packing.decode [0,0,16,0,18,0,8,0,4,6,0,0,0,10,0,12,0,0,22,20,1715,14,1] [0x1d2966c70db3abec31f7391ec545797635fb842a3d6ababd75ab357aad62bbe6acdfa7beadd820ecd1a53bb5a2ecebde9be77,
0x486bd67ad477549357ac3564dc497ae02b375eb2dab58acf4d3dd52eb579d5279b86ac9a7be73d62b380a397980a124899134a64df3bbf7,
0xf6293a34efd0df3db7fe75ebb15c3ae5d1556926e93466acefbbf587eac6c117668c357e269db922d5ab4a61ab26fa5261f951,
0x106e14db7d9666cd1937ceefd0df2e5c71775eb3d8ac1875df70ec7779e921bdcea9937ceb6d29754dfa5baa58f7b7cf6dff9d7a,
0xd6ac69f358acd6d79602b567140df576a68c3d80ace0dcda041e76167f6a9b1356714fa9c1a649b75e6ace297beadd8b2da9d33,
0xcb37ee60964ed3073bf7d26bd445f77ef9248e5b62cbaa6fd3baa438ad48d1a727b0c723d8cd2d4feef077ce36c56175e5c3ad691e3d365,
0x1c1bc8f62fc0eb6fab768cb1a4d074ae0317618ebd2b7b843bd509ef1933920692874a57b0c723d8ebcefab41656c5565363c9f62cb,
0xbc3b9e3cd6877adec31c8f63fb3bed601b7b96583791d7bdf680fd2d82336efd3b34021d9cfa4d47718e48f23a537ee8e8a52,
0x7e796d7acfcdc194c6e7400526dc97991969421f9f4a558d1e33c8f63af2017de47b1084ba3da322af54bee4c147e6ddf3be2bd65d9dc,
0x1fa695ce7957e675307751a648dee383271aeacdfb43f5636087d9a3edcef4f2ebd0d4be]
def needed:List F0:=[7]
def banned:List F0:=[6,8,9]
abbrev S:=PencilGround.S
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 3}(V:Valid S E T)
  (support:∀x∈needed,∃f:Fin 3,T.value f.castSucc (singletonTest x)=true)
  (no:∀z∈banned,∀f:Fin 3,T.value f.castSucc (singletonTest z)=false):False:=
 PencilGround.prove needed banned keys 0xa28a28a28a28aa96c935526ba6baeba6aa6ba6ba69a65ae8aaaa20a2892492482092492aaa8aa8a28aa4965b2492492492492492492492482082492492082092491249241249249249249249249249249249249249249249249049249249249249249249249249249249249249249 (readPlans 267 actions []) (by decide +kernel) V support no
end
end PencilDomainBMissing
namespace PencilDomainAPoint
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay
noncomputable section
def keys:List Nat:=SchemaCatalog1.atCase 4
def actions : List Nat :=
  Packing.replayData (Packing.decode [0,3,0,21,0,0,0,0,1,5,29,13,11] [0x87b5703afc9141ddc49c1c7003,
0x8bf41dff7f283f1b39c46d51ce1c,
0x63638fbdb5d9b69dc06c9dc3aa8a477ea9,
0x1995558d01ddd541beeaedcafc1d53cd5,
0x37ff52d356c4dbeb626aeedbf37de1efdbeed39,
0x14ad9e40e9ceaaa5f56d4ef3ac3ab7dbb,
0x15]) (Packing.decode [0,0,18,0,0,0,0,8,20,1401,553,0,10,501,0,0,0,0,539,729,0,105,99,0,0,453,0,517,791,0,643,0,829,557,0,0,0,73,0,375,525,16,0,14,12] [0x8294d0eb6b50f565eb7de768cacccce89c091f8d45ea75de9da3db7b1ddad744d2350877a8f507564fd42c76dddad74c877aea95088eb16b1c2d74cd9f547a7f4c5e350,
0x1cd996a751c20717b2ca3391485ffc9ea7d6dbbb9ad535809fd0633e12793471184b3876a40dc70f1c6a1237a17f347dfedf7adb7a00f8a1ff01c1766457f,
0x39ad6e977bd7014acdc092892bd566e02808c2a0d103851f4e8f36f5b93e1e82d0502de1c14a686c7b56ed5996a2712f8717a5d8506f672ba712e4ff,
0x69527e358f6adda4e25c8bcff4fb5e589665a9c2068f36d389722f3febcb11b8ceb065597a39101c0e617c7fad829c9d1e6defc3cdd59eb1aa1d627d712dd,
0x45e38f3bcf5b19b828e39907ca38e53c2f87f181f28e394f0be1fced5e3030c8d3a38f3c8e321880367c6b0dc711f4af4ab807c230885ab,
0x26fa768f85ed5bab4f87e8df9a379f85b8d2647ea82d0502dc675712ddad6c66e0a38cb9d87d52fb4873703e8b709101bfe8a1480ef70faa5cf472c7b,
0x1f6]) (Packing.decode [0,0,0,4,8,16,0,0,18,0,10,6,0,14,12] [0x2bb08372b7011a93ba04fa2710b46ead685c0ecf12b0866c8d2f5d592a8489c0db61b01b95fd36f5fd095cb1c7c4cd6db0cd851d84f7c0d7f675ff2c05873d,
0x48cbb96e30585148645e781d35e905fddd9d7dcce2ef1f872c01c2a201661d356a70c19f4e8c41a5469b]) (Packing.decode [0,0,8,0,16,4,0,0,10,0,18,14,0,12,6] [0x346a7b9716270c1b92e58034ae3975bbaf3a1e12f87c663331c87a34b2bc210bd49925d1f6079bec89411bd9dc37c47e07,
0x55d4a540af358e9ac03bfadeb1a8666f534fb1253b319ffa791dffd639be759952f755c5c7e65b6d2a4a8a])
def needed:List F0:=[2,7]
def banned:List F0:=[9,11,12]
abbrev S:=PencilGround.S
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem excludes {E:Nat}{T:Tables 3}(V:Valid S E T)
  (support:∀x∈needed,∃f:Fin 3,T.value f.castSucc (singletonTest x)=true)
  (no:∀z∈banned,∀f:Fin 3,T.value f.castSucc (singletonTest z)=false):False:=
 PencilGround.prove needed banned keys 0x4145144145145104924924105104924924109644a6492d74d34d34820820d31cb2cb2c30c30c34820c30820820d31cb2cb2c30514514514b6a8a2aa2aa2aaa8865965961825248b6db6c925228008025925ae9a69269a49269aedb6d94106520420432cb2c90414520822510c30cb2492c30514492492492492492492492490410410410410492490412492492492249248241249209249249209249249249249249249249249249249249249249249249249249249249048249249249249249249249249249249249241249249249 (readPlans 387 actions []) (by decide +kernel) V support no
end
end PencilDomainAPoint
end
section
namespace Fano.Holes.Physical.PencilShape.Tight
open Finset PencilSym
theorem pointFree {E:Nat}{T:Tables 3}(v:Valid I E T)(hot:Any T 7)
  (quiet:∀x∈banned true,¬Any T x)
  (all:∀U:Tables 3,Valid I E U→(∀x∈([7,8,10,11,12]:List F0),Any U x)→
   (∀x∈([6,9]:List F0),¬Any U x)→False)
  (missing:∀U:Tables 3,Valid I E U→Any U 7→(∀x∈([6,8,9]:List F0),¬Any U x)→False):False:=by
 classical
 by_cases full:∀x∈([8,10,11,12]:List F0),Any T x
 ·apply all T v
  ·intro x mem
   rcases List.mem_cons.mp mem with rfl|m
   ·exact hot
   ·exact full x m
  ·have sub:∀x∈([6,9]:List F0),x∈banned true:=by decide
   exact fun x m=>quiet x (sub x m)
 obtain ⟨z,hz⟩:=Classical.not_forall.mp full
 have mem:=Classical.not_imp.mp hz
 have move:∀z∈([8,10,11,12]:List F0),∃a b c:Fin 4,∀x∈([6,8,9]:List F0),
   moved a b c x=z ∨ moved a b c x∈banned true:=by
  set_option synthInstance.maxSize 1024 in decide +kernel
 obtain ⟨a,b,c,off⟩:=move z mem.1
 let U:=(perm c).pull ((perm b).pull ((perm a).pull T))
 have vu:Valid I E U:=(perm c).valid_pull (preserves c) ((perm b).valid_pull (preserves b) ((perm a).valid_pull (preserves a) v))
 have value (f:Three)(x:F0):singletonAt U f x=singletonAt T f (moved a b c x):=by
  simp only [U,singletonAt,Relabel.pull,(perm c).singles,(perm b).singles,(perm a).singles];rfl
 have act (x:F0):Any U x ↔ Any T (moved a b c x):=exists_congr (fun f=>(value f x) ▸ Iff.rfl)
 apply missing U vu ((act 7).mpr (by simpa only [moved,fixed] using hot))
 intro x hx yes
 rcases off x hx with eq|no
 ·exact mem.2 (eq ▸ (act x).mp yes)
 ·exact quiet _ no ((act x).mp yes)

theorem pureClose {D:aJ}(h:a9 14 D)(hd:be D){b:F0→Nat}(hb:dz 14 D b)
  (pos:Ticket D b≃Three)(ord:Ordering pos){E:Nat}(V:Valid I E (compile h hb pos))
  (inc:I⊆aN 14 D)(hub:Three)(hot:singletonAt (compile h hb pos) hub 7=true)
  (pure:∀z:F0,z≠7→singletonAt (compile h hb pos) hub z=false):False:=by
 apply close h hd hb pos ord V inc hub hot pure
 intro d U v support on absent
 have hn: ∀z∈banned d,∀f:Three,singletonAt U f z=false:=fun z mem f=>Bool.eq_false_iff.mpr (fun yes=>absent z mem ⟨f,yes⟩)
 cases d
 ·apply PencilDomainAPoint.excludes v _ hn
  intro z mem;simp [PencilDomainAPoint.needed] at mem
  rcases mem with rfl|rfl
  ·exact on rfl
  ·exact support
 ·apply pointFree v support absent
  ·intro W valid supp off
   apply PencilDomainBAll.excludes valid supp
   exact fun z hz f=>Bool.eq_false_iff.mpr (fun yes=>off z hz ⟨f,yes⟩)
  ·intro W valid supp off
   apply PencilDomainBMissing.excludes valid _ (fun z hz f=>Bool.eq_false_iff.mpr (fun yes=>off z hz ⟨f,yes⟩))
   intro z hz
   have eq:z=7:=List.mem_singleton.mp hz
   exact eq ▸ supp

end Fano.Holes.Physical.PencilShape.Tight
end
section
namespace Fano.Holes.Physical
open Finset Surplus Selective Selective.Five
noncomputable section
theorem uniqueMixedPort {D:aJ}(h:a9 14 D)(hd:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(ord:Ordering pos){i n:F0}{f:Fin q}(ii:i∈aN 14 D)(adj:aH i n)
  (active:singletonAt (compile h hb pos) f n=true)
  (unique:∀g,singletonAt (compile h hb pos) g n=true → g=f)
  (mixed:∃m,m≠n ∧ singletonAt (compile h hb pos) f m=true):
  ∃j:Fin 2,((compile h hb pos).host (Fin.natAdd 14 f,j)).val=whereRaw (compile h hb pos) i:=by
 let P:=net h hb pos hd ord
 let T:=compile h hb pos
 obtain ⟨V⟩:=hasView h hd hb pos ord (cl.mp ii)
 have loc:=view_where h hd hb pos ord (cl.mp ii) V
 have sign (g:Fin q)(z:F0):singletonAt T g z=P.signal g.val (single z):=singleton_read h hb pos g z
 have zero(k:Nat)(lt:k<P.last):P.signal k (single i)=false:=by
  let g:Fin q:=⟨k,lt⟩;let t:=pos.symm g
  have eq:(pos t).val=k:=congrArg Fin.val (pos.apply_symm_apply g)
  change read h hb pos k _=_
  rw [←eq,read_feature];exact ineligible_single h hb t (cl.mp ii)
 obtain ⟨s,atI,row,col⟩:=P.cover _ _ _ (V.comparison n adj)
 cases tagS:P.tag s with
 | inl v=>
  have raw:=P.rawAt s _ _ v tagS row col
  have vn:v=n:=by
   rcases Bool.or_eq_true_iff.mp raw.1 with l|r
   ·have eq:v=i:=of_decide_eq_true l;subst v
    have bad:False:=by simpa [single] using raw.2
    exact bad.elim
   ·exact of_decide_eq_true r
  subst v
  have pn:P.signal f.val (single n)=true:=(sign f n).symm.trans active
  obtain ⟨t,bound,tg,rr,_⟩:=P.source f.isLt.le (P.internal f.val f.isLt _ _ pn (zero _ f.isLt)) (n:=n)
   (fun v on _=>by simpa [single] using on)
  have lt:=lt_of_le_of_lt bound f.isLt
  let g:Fin q:=⟨_,lt⟩
  have eq:=unique g ((sign g n).trans (P.rowOn t _ lt rr))
  obtain ⟨m,mn,on⟩:=mixed
  have off:=anchored_pure V adj s t atI tagS row tg rr lt zero m mn
  have on':P.signal (P.atWire t) (single m)=true:=(sign g m).symm.trans (eq ▸ on)
  rw [on'] at off;contradiction
 | inr k=>
  obtain ⟨early,yes,_⟩:=P.extraAt s _ _ k tagS row col
  rw [atI] at early
  have lim: k<P.last:=lt_of_lt_of_le early V.bound
  let g:Fin q:=⟨k,lim⟩
  have gf:=unique g ((sign g n).trans ((V.early k early n).symm.trans yes))
  obtain ⟨t,named,tk⟩:=feature_name h hb pos s k tagS
  have eq:pos t=f:=(Fin.ext tk : pos t=g).trans gf
  let j:Fin 2:=(portID h hb pos s).2
  have id:portID h hb pos s=(Fin.natAdd 14 f,j):=by
   apply Prod.ext
   ·change labels pos ((s.1.lift s.2).name h hb)=Fin.natAdd 14 f
    rw [named,labels_feature,eq]
   ·rfl
  refine ⟨j,?_⟩;rw [←id]
  exact (congrArg Fin.val (compiled_cell h hb pos s).2.1).trans (atI.trans loc)
end
end Fano.Holes.Physical
end
section
namespace Fano.Holes.Physical.PencilShape
open Finset Selective
def threeInput (i z k:F0)(v:F0):Bool:=decide (v=i∨v=z∨v=k)
theorem apart (a b:F0)(off:aQ a b=false): ¬ aH a b:=by
 intro hit
 rw [(aK ..).mpr hit] at off
 contradiction
theorem threeNegative {i z k : F0} (iz : aQ i z=false) (ik : aQ i k=false) (zk : aQ z k=false) :
   ¬ eA (threeInput i z k) := by
 intro yes
 obtain ⟨a,b,ab,ha,hb⟩ := (f5 _).mp yes
 have aa := of_decide_eq_true ha
 have bb := of_decide_eq_true hb
 change a=i ∨ a=z ∨ a=k at aa
 change b=i ∨ b=z ∨ b=k at bb
 rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl <;>
   first | exact bW _ ab | exact (apart _ _ iz) ab | exact (apart _ _ ik) ab | exact (apart _ _ zk) ab
         | exact (apart _ _ iz) (bh ab) | exact (apart _ _ ik) (bh ab) | exact (apart _ _ zk) (bh ab)
def canSeparate (i j z:F0):Prop:=∃k:F0,aQ j k=true∧aQ i z=false∧aQ i k=false∧aQ z k=false
instance (i j z:F0):Decidable (canSeparate i j z):=by unfold canSeparate;infer_instance
theorem pairSeparates : ∀a b:Three, a≠b → ∀z:F0,z≠7 → canSeparate (center a) (center b) z ∨ canSeparate (center b) (center a) z := by decide +kernel
theorem center_on: ∀ i:Three,aQ (center i) 7=true:=by decide +kernel
theorem coownerPure {D:aJ}(h:a9 14 D)(hd:be D){b:F0→Nat}(hb:dz 14 D b)
  {q:Nat}(pos:Ticket D b≃Fin q)(ord:Ordering pos)
  (inc:∀i : Three,center i∈aN 14 D) {f : Fin q}
  (on:singletonAt (compile h hb pos) f 7=true)
  (one:∀g,singletonAt (compile h hb pos) g 7=true → g=f)
  {i j:Three}(ne:i≠j)(same:whereRaw (compile h hb pos) (center i)=whereRaw (compile h hb pos) (center j)) :
  ∀z:F0,z≠7 → singletonAt (compile h hb pos) f z=false := by
 intro z diff
 have separate {a b:Three} (equal:whereRaw (compile h hb pos) (center a)=whereRaw (compile h hb pos) (center b))
   (possible:canSeparate (center a) (center b) z) : singletonAt (compile h hb pos) f z=false := by
  obtain ⟨k,adj,az,ak,zk⟩:=possible
  let c:=threeInput (center a) z k
  have ci : c (center a)=true := by simp [c,threeInput]
  have cz : c z=true := by simp [c,threeInput]
  have ck : c k=true := by simp [c,threeInput]
  obtain ⟨g,yes,off⟩:=shared_comparison_profile h hd hb pos ord (inc a) (inc b) ((aK ..).mp (center_on a)) equal c (threeNegative az ak zk) ci ⟨k,(aK ..).mp adj,ck⟩ ⟨f,on⟩
  exact (one g yes) ▸ off z cz
 rcases pairSeparates i j ne z diff with direct|reverse
 ·exact separate same direct
 ·exact separate same.symm reverse
end Fano.Holes.Physical.PencilShape
end
section
namespace Fano.Holes.Physical.PencilShape
theorem portPurity {D:aJ}(h:a9 14 D)(hd:be D){b:F0→Nat}(hb:dz 14 D b)
  {q:Nat}(pos:Ticket D b≃Fin q)(ord:Ordering pos)
  (inc:∀i : Three,center i∈aN 14 D) {f : Fin q}
  (on:singletonAt (compile h hb pos) f 7=true)
  (one:∀g,singletonAt (compile h hb pos) g 7=true → g=f) :
  ∀z:F0,z≠7 → singletonAt (compile h hb pos) f z=false := by
 classical
 intro z ne
 apply Bool.eq_false_iff.mpr
 intro yes
 choose seat site using fun i : Three => uniqueMixedPort h hd hb pos ord (inc i) ((aK ..).mp (center_on i)) on one ⟨z,ne,yes⟩
 have pair : ∀ t : Three → Fin 2,∃i j,i≠j ∧ t i=t j := by decide +kernel
 obtain ⟨i,j,ij,equal⟩:=pair seat
 have owner : whereRaw (compile h hb pos) (center i)=whereRaw (compile h hb pos) (center j) := by
  rw [←site i,←site j,equal]
 rw [coownerPure h hd hb pos ord inc on one ij owner z ne] at yes
 contradiction
end Fano.Holes.Physical.PencilShape
end
section
namespace Fano.Holes.Slots
def signAt {q}(h:Fin q)(m:F0):Atom q:=.value h.castSucc (singletonTest m)
end Fano.Holes.Slots
end
section
namespace PencilCases
open Fano Fano.Holes Fano.Holes.Slots
def S:Finset F0:={0,1,3}
def units (mask:Nat):List (Literal 3):=
 (List.finRange 3).map (fun j=>(mask.testBit j.val,signAt j 7))
theorem units_sat (w:Atom 3→Bool)(mask:Nat)
  (pattern: ∀ j:Fin 3,w (signAt j 7)=mask.testBit j.val):
  ∀ c∈(units mask).map (fun p=>[p]),∃ p∈c,w p.2=p.1:=by
 intro c hc
 obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hc
 obtain ⟨j,_,rfl⟩:=List.mem_map.mp hp
 exact ⟨_,List.mem_cons_self,pattern j⟩
end PencilCases
end
section
namespace PencilDistinct
open Fano Fano.Holes Fano.Holes.Slots
def Denies (m:Nat):Prop:=∀ w:Atom 3→Bool,
 (∀ s:Schema 3,schemaOK PencilCases.S s=true → ∃p∈schemaClause PencilCases.S s,w p.2=p.1) →
 (∀ x∈([7]:List F0),∃ j:Fin 3,w (.value j.castSucc (singletonTest x))=true) →
 (∀j:Fin 3,w (signAt j 7)=m.testBit j.val)→False
theorem masks: ∀ b:Fin 3→Bool,(∃i,b i=true) →
  (∃i,b i=true ∧ ∀j,b j=true→j=i) ∨
  (∀i,b i=(3:Nat).testBit i.val)∨(∀i,b i=(5:Nat).testBit i.val) ∨
  (∀i,b i=(6:Nat).testBit i.val)∨(∀i,b i=(7:Nat).testBit i.val):=by decide +kernel
theorem uniqueSeven (three : Denies 3) (five : Denies 5) (six : Denies 6) (seven : Denies 7)
  {E : Nat} {T : Tables 3} (V : Valid PencilCases.S E T)
  (hot : ∃ h : Fin 3,T.value h.castSucc (singletonTest 7)=true) :
  ∃ h : Fin 3,T.value h.castSucc (singletonTest 7)=true ∧
   ∀ j : Fin 3,T.value j.castSucc (singletonTest 7)=true → j=h := by
 obtain ⟨w,val,schemas⟩:=schema_sound_values V (Or.inr (by decide +kernel))
 have supports : ∀ x∈([7]:List F0),∃j:Fin 3,w (.value j.castSucc (singletonTest x))=true := by
  intro x hx
  have eq : x=7 := by simpa using hx
  subst x
  obtain ⟨i,hi⟩:=hot
  exact ⟨i,(val _ _).trans hi⟩
 rcases masks (fun i=>w (signAt i 7)) (supports 7 (by decide)) with one|a|a|a|a
 ·obtain ⟨i,yes,unique⟩:=one
  exact ⟨i,(val _ _).symm.trans yes,fun j hj=>unique j ((val _ _).trans hj)⟩
 ·exact (three w schemas supports a).elim
 ·exact (five w schemas supports a).elim
 ·exact (six w schemas supports a).elim
 ·exact (seven w schemas supports a).elim
end PencilDistinct
end
section
namespace PencilDistinct
open Fano Fano.Holes Fano.Holes.Slots LRAT Replay
noncomputable section
def dataFormula (m dirs:Nat)(cs:List Nat):=
 let raw:=parseTheory PencilCases.S cs
 let extra:=fun F=>requireSupports [7] F ++ (PencilCases.units m).map (fun p=>[p])
 internFormula (extra raw) (extra (exactDefinitions PencilCases.S dirs raw))
theorem maskLaw (m dirs:Nat)(cs:List Nat)(h:¬FormulaSat (dataFormula m dirs cs)):Denies m:=by
 intro w hv hot pattern
 apply h (internFormula_sat w _ _ ?_)
 intro c hc
 rcases List.mem_append.mp hc with orig|unit
 ·exact requireSupports_sat _ (exactDefinitions_sat dirs _ (parseTheory_sat cs hv) hv) hot _ orig
 ·exact PencilCases.units_sat w m pattern _ unit
def allKeys:List Nat:=SchemaCatalog1.atCase 5
def useAt : List Nat :=
  Packing.decode [0,0,5,0,0,8,0,23,0,6,13,15,0,9,0,3,0,7,31] [0xaa69dcedd9a777ebdf3fa7a1fffffe7fcfbeb9fdfffcb3f9b767bcc7d,
0x8d8d620aab6ee58bf962fe5b3cdecde60d836bbddfbaff529ffb,
0xbca72b74679a1c7784c0dd6b8dd6eb7729cadd3634762c631,
0x46dc4fa9a014fb5eb7b7975cb14d6253a9e5895ed8d6ec337f71e182c79,
0x11b16dc016da27683200075d217a5d6029cb129ffcf0aba15,
0xb41e858aba22e0fbcb128cc66bde5d0a6e3d7279619121912714376b,
0x15d58c580d80c01551e5895ec3aeb93bab7b7b733fb7ea69dac,
0x1db39b32244b6fdeebb5fbefbfebfbff2efbf6f6aad000558c,
0xf8e678fb3c7d8a301144602aeecc39b0acc959a124a1b,
0x1cc779999999e6660dddf31f3333d9e399e24b33c7d892cc,
0x73b39cedefbefbefbefb9f7df1f7d55557333cccc7777,
0xaaaaaab9]
def keysAt (i:Nat):=Packing.selectMasks i allKeys useAt
def actTab : List Nat := Packing.replayData (Packing.decode [0,0,0,0,0,0,1,5,29,13,11,21,3] [0x3a37399ad39ab88a08209f9a7e7ffc0,
0xc482a5b3c729a198ff9b6df9ff3b,
0xf57d5639611142b22851c8fcaa8568ca6a5,
0x3ff2b5f35f3cb739d7cf3cfc0,
0xf186c579997f0eaecf2b8cf4de73,
0xfaaabe9f2af1f3ea2142e593]) (Packing.decode [0,0,0,14,0,0,729,435,0,10,0,6,8,12,0,16,0,20,18] [0x16ee5467bb3073a58d6572c69b3424e73d78b1acae5983bdd4a2086a5bb951d1710110c29366b34a4f72c56cb65374d4bd1f1743b560ee6eb967b37d37eb7fb553d0ed583b962b0afc5,
0x69aba1d05c2141ae430a4f3a137a566d3516344293cee96f519a4caec00ae10765d72bfe00023a010045d5bf84115d7538b2a38201229240af5ad389977806b63fdf0a0e01a9,
0x653bb92f00300d4b771eb2a34408ed466a0fe2ea2936fe10bad2ea4adfda8cdd5422ecaec00ae106fec00ae10e80cf4cb9e22c44082e04043f2e302ea4293cee96f519b75,
0x37d03ec8f838954745396ce8f921e13ef889a7113dce6dc022062af28468868b68d7c9c82d9f26259aa2269c44f73a61b3ea8faa15e508d10d16d1af93906f66e46e70c3a5b08d3889ee7103,
0x7ba15c33c274c76a3b2847092cb2a3867ad37752d0c980d51dbbe50ae19dd4292c28ed4f8ac44d3811819b1612c5fc00044288de5b3a6b12cac4b2fbcc92b77738694ce741b10394a2,
0x4f4edd8cb61f3408a5809bae9380e5161557648668c7bbeb3a889a7023113a529748625491ca0b763a2aa3a15ba8574819c263acd7adec470]) (Packing.decode [0,0,16,14,0,0,8,12,0,4,0,10,6] [0x13f1afa68cd7b13cbac2bddb4c37187367f7e3e330e0b02010060682cbc3850f2bc4e16c99514d1c73329e4a723a16c716b41355ff9d767a71,
0x29afb7942edb431bc008eb7]) (Packing.decode [0,0,6,4,0,0,12,10,0,8,0,16,14] [0x2561240f5ccdc466e0a3c3e82f7b4e13c8c728e15215c0ba3486bfefdfeb63059624145263c93d6a8b4153080d746822,
0x7bfbfd9f0be656635b72a69ec9a520dd6e1065fa1ff6])
def rp6 : List Nat :=
  Packing.decode [0,0,1,0,0,0,145,599,0,577,12,0,16,0,0,8,1379,0,1375,2579,0,0,20,0,0,0,2591,2563,335,0,0,575,0,10,53,0,589,2599,0,22,0,18,0,14,0,143,1913] [0x8dcda247d5ed09130cd8d9b241b1a1cd12733223cc3363617927043b0d33fd48776a48c5e4776a0ec776a26cda8436b9347f4fa0904c757922de6d15a118c9d76e356,
0xbaf0f4ee009bac9534766d125aba2ffea4344daba2ff681d9b44dcb9fbe3db3f7d43aada3b51b18f0c80512683349595231ddb9fbea58fdf6995547eaa,
0x108316637728b3e39bad556a9b05459f1cdd69ab1f1ccc6a33521d3482e491471b704818f1f859ae492a3a3f59904473934c862f6ee7ef8ebd7100a0cdc64fdf0e8,
0x3251ce37192893898ecff81c4c4ff81cd560a8b724be39a0ccc67525167c7341998d536aab05459f1cd066633773fe07d1fd3cb1e4a24e26e3c9e0a8b7248a39baca2dc92f8e7e27a26eb4d1f86,
0x57e68b5af257cf84ffd1bcfccfeaa4f982f25291182f212bc9210ecda24c17d715791dd9f9ff9b82aaaec5495a30b78f1693f8e8fc55692eee9785,
0x452d2b56795acf6515eb8a27ba21d229695ab3ca3629659e5c371e2962e188ec424ee952c5a35de2cf71ef6e4ad2e1d6f26599daa799d8aa77126f3f33fbce5892aa109886c3131,
0x11e9bd0abc8393b773ef65179cf774dc7deca2bddd370e0c7a67b28e0c7a6ab21bed0e2c348c6d32487d623ef65179ddd25ae7c2bddd37158d4e4f9cc76863a,
0x1c6de2e7a5af5dd151556c484eb7701b7cad3f65179c296ae8b46bbcfbd9457aedd191f4b2d8901b098eec9bcfccead3f79cb322b4f15c7c7ae2a5246b15a63e3d71,
0x422194f357b992afa86d6636aba68eed2a68f6ca9a1d4e4973c3d31c18f8c7473921d1534a7fb43ab07a63e3dd12a1abc9529fed0facceddd254b14b0760dbe8,
0x4cecb3caf6547ea7abd4d3746b73df7a2ca6d1faa8dd1fbd569f3b79c59799cc6c63674f272673c9c4571b3a3b57d455d7d5ce,
0x134347d679b9eafebcf688e776e1bed0f6c94ac657373939a]
def rp7 : List Nat :=
  Packing.decode [0,0,0,14,16,20,0,2,18] [0x2004ac41b79880a4ae2341b02e41b02ee5dfefeb89de4d2f]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem d3:Denies 3:=maskLaw 3 0x410414514511564551492492820494511514514514500c30820820d30820820410d74820820d75820820c30514820820575820820c305041040a29041041040a29041041b4922b8c922ca28a289228a0820a28a28aa8aa3041041040aa3041041040949225248a49248821249b25248aab248b29249225248841041025249aa9248a6b248924924924924924949224924912412492492492492492492412492492492492492492492492492492496c9049249249249241249249249 (keysAt 0) (checkPlan_sound (p:=(readPlans 193 (actTab.take 450) [])) (by decide +kernel))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem d5:Denies 5:=maskLaw 5 0x514555514451514554514451514555514555b75560835de0832ca0835d20815d60832ca0815520815d608124a0815960820820814520815460832ca08329369369145125145554a49244a44a4854820814854534820820820d75935de4da4514514514515d34924912912932915c644a44924924924929124a28945082412492492c924924924924d2c82412492492492492492492592492492492c8249049249249249049249249 (keysAt 1) (checkPlan_sound (p:=(readPlans 182 ((actTab.drop 450).take 408) [])) (by decide +kernel))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem d6:Denies 6:=maskLaw 6 0x224ad514820820820414514514421d34d34cb2820820d54d34cb2820820254534c124a08208154524a0820835514d76924492575820820820814514b54524924492514820820820494d76924492490512292ca4041209049249249249249249249049249249249249241249249249209049249249249249249249249248249249249249249249 (keysAt 2) (LearnedRows.sound (cs:=(LearnedRows.rows rp6)) (by decide +kernel))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem d7:Denies 7:=maskLaw 7 0xa28a28a288a2aa3041041040a6b0410410418212492290410410410228492484124924924924f248249249249269 (keysAt 3) (LearnedRows.sound (cs:=(LearnedRows.rows rp7)) (by decide +kernel))

def onlySeven:=@uniqueSeven d3 d5 d6 d7
end
end PencilDistinct
end
section
namespace Fano.Holes.Physical
theorem collinear7 {D:aJ}(h:a9 14 D)(hd:be D){b:F0→Nat}(hb:dz 14 D b){q:Nat}
  (pos:Ticket D b≃Fin q)(ord:Ordering pos)(sub:({0,1}:S0)⊆aN 14 D):
  ∃k:Fin q,(compile h hb pos).value k.castSucc (singletonTest 7)=true :=
 (pair_profiles h hd hb pos ord (i:=0) (j:=1) (n:=7)
  (sub (by decide)) (sub (by decide)) (by decide)
  ((aK ..).mp (by decide +kernel)) ((aK ..).mp (by decide +kernel))).1
end Fano.Holes.Physical
end
namespace Fano.Holes.Physical
theorem mixedSevenApply
  (close: ∀ {E:Nat}{T:Tables 3},Valid ({0,1,11}:S0) E T →
   (∃ k:Fin 3,T.value k.castSucc (singletonTest 7)=true)→False)
  {D:aJ}(h:a9 14 D)(hd:be D)(size:D.length=27)
  (eq:aN 14 D=({0,1,11}:S0)):False:=by
 obtain ⟨b,hb⟩:=dB bn h.1 (bl hd)
 obtain ⟨pos,ord⟩:=ordered_features h size hb
 have count:(aN 14 D).card=3:=by rw [eq]; decide
 let f:=pos.trans (finCongr count)
 have order:Ordering f:=fun u v=>ord u v
 have V:=validFor h hd hb f order
 rw [eq] at V
 exact close V (collinear7 h hd hb f order (by rw [eq]; decide))
theorem mixedSevenClosed {D:aJ}(h:a9 14 D)(hd:be D)(size:D.length=27)(eq:aN 14 D=({0,1,11}:S0)):False:=by
 apply mixedSevenApply _ h hd size eq
 intro E T V supported
 exact SchemaQ3MixedDense.excludes V (fun x hx=>by
  have yes:x=7:=by simpa using hx
  subst x
  exact supported)
end Fano.Holes.Physical
section
namespace Fano.Holes.Physical
theorem pencilClosed {D:aJ}(h:a9 14 D)(hd:be D)(size:D.length=27)(id:aN 14 D=({0,1,3}:S0)):False:=by
 obtain ⟨b,hb⟩:=dB bn h.1 (bl hd)
 obtain ⟨pos,ord⟩:=ordered_features h size hb
 have count:(aN 14 D).card=3:=by rw [id];decide
 let f:=pos.trans (finCongr count)
 have order:Ordering f:=fun u v=>ord u v
 have V:=validFor h hd hb f order
 rw [id] at V
 have inc:∀i:PencilShape.Three,PencilShape.center i∈aN 14 D:=by rw [id];decide +kernel
 have hot:=collinear7 h hd hb f order (by rw [id];decide)
 obtain ⟨g,yes,single⟩:=PencilDistinct.onlySeven V hot
 exact PencilShape.Tight.pureClose h hd hb f order V (by rw [id];exact fun _ x=>x) g yes
  (PencilShape.portPurity h hd hb f order inc yes single)
end Fano.Holes.Physical
end
section
namespace Fano.Holes.Physical.QuadPorts
section
open Finset
abbrev Vtx:=Fin 4
abbrev Ln:=Fin 6
def vertex:Vtx→F0:=![0,1,2,5]
def label:Ln→F0:=![7,8,9,10,12,13]
def star (i:Vtx):Finset Ln:=univ.filter (fun n=>aQ (vertex i) (label n)=true)
def cut (i:Vtx)(z:F0):Bool:= z==vertex i || (decide (7≤z.val) && !(aQ (vertex i) z))
set_option maxHeartbeats 0 in
theorem geometry:(∀i:Vtx,(star i).Nonempty ∧ ∃n:Ln,n∉star i) ∧
 (∀i j:Vtx,i≠j→(∃n∈star j,n∉star i) ∧ ∃n:Ln,n∉star i∧n∉star j) ∧
 (∀i:Vtx,∀n:Ln,∃m:Ln,m≠n∧m∉star i):=by decide +kernel
abbrev Safe {q:Nat}(o:Vtx→Fin (q+1))(i:Vtx):Prop:=o i=Fin.last q ∨ ∃j,j≠i∧o j=o i
def carriers {q:Nat}(s:Fin q→Finset Ln):Finset (Fin q):=univ.filter (fun f=>(s f).Nonempty)
structure Data (q:Nat) where
 s:Fin q→Finset Ln
 o:Vtx→Fin (q+1)
 port:Fin q→Fin 2→Fin (q+1)
 active:∀n,∃f,n∈s f
 blank:∀i f,o i=f.castSucc → s f=∅
 cutWitness:∀i,Safe o i→∀n∈star i,∃f,n∈s f ∧ s f⊆star i
 usePort:∀i,∀n∈star i,∀f,n∈s f → (∀g,n∈s g → g=f) → (∃m∈s f,m≠n) → ∃b,port f b=o i
theorem eitherCarrier {α:Type}[DecidableEq α]{S:Finset α}(cap:S.card≤2){f g:α}(hf:f∈S)(hg:g∈S)(ne:f≠g)
  {k:α}(hk:k∈S):k=f∨k=g:=by
 by_contra! bad
 have three:2<S.card:=two_lt_card.mpr ⟨f,hf,g,hg,k,hk,ne,bad.1.symm,bad.2.symm⟩
 omega
set_option maxHeartbeats 0 in
theorem repeatPort (b:Vtx→Fin 2)(i:Vtx):∃j k:Vtx,j≠i ∧ k≠i ∧ j≠k ∧ b j=b k:=by
 have test:∀a b c d:Fin 2,∀i:Vtx,∃j k:Vtx,j≠i ∧ k≠i ∧ j≠k ∧ (![a,b,c,d]:Vtx→Fin 2) j=(![a,b,c,d]:Vtx→Fin 2) k:=by decide +kernel
 have eq:(![b 0,b 1,b 2,b 3]:Vtx→Fin 2)=b:=by funext j;fin_cases j <;> rfl
 simpa only [eq] using test (b 0) (b 1) (b 2) (b 3) i
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem impossible {q:Nat}(X:Data q)(small:q≤5)(cap:(carriers X.s).card≤2):False:=by
 classical
 let H:=carriers X.s
 have mem {f:Fin q}{n:Ln}(on:n∈X.s f):f∈H:=mem_filter.mpr ⟨mem_univ _,n,on⟩
 have seen {i:Vtx}(si:Safe X.o i):∃f∈H,∃g∈H,f≠g ∧ X.s f=star i ∧ ∀n:Ln,n∉star i→n∈X.s g:=by
  obtain ⟨z,zo⟩:=(geometry.1 i).2
  obtain ⟨g,gz⟩:=X.active z
  obtain ⟨a,ai⟩:=(geometry.1 i).1
  obtain ⟨f,af,sub⟩:=X.cutWitness i si a ai
  have ne:f≠g:=by rintro rfl;exact zo (sub gz)
  have alt {k:Fin q}{n:Ln}(on:n∈X.s k):k=f ∨ k=g:=eitherCarrier cap (mem af) (mem gz) ne (mem on)
  refine ⟨f,mem af,g,mem gz,ne,Subset.antisymm sub ?_,?_⟩
  ·intro n ni
   obtain ⟨k,nk,s⟩:=X.cutWitness i si n ni
   rcases alt nk with rfl|rfl
   ·exact nk
   ·exact (zo (s gz)).elim
  ·intro n ni;obtain ⟨k,nk⟩:=X.active n
   rcases alt nk with rfl|rfl
   ·exact (ni (sub nk)).elim
   ·exact nk
 have many {i:Vtx}{g:Fin q}(ports:∀j:Vtx,j≠i→∃b,X.port g b=X.o j):∃j:Vtx,j≠i ∧ Safe X.o j:=by
  have p:∀j:Vtx,∃b:Fin 2,j≠i→X.port g b=X.o j:=by
   intro j;by_cases ji:j=i
   ·exact ⟨0,fun ne=>(ne ji).elim⟩
   ·obtain ⟨b,eq⟩:=ports j ji;exact ⟨b,fun _=>eq⟩
  choose b hb using p
  obtain ⟨j,k,ji,ki,jk,eq⟩:=repeatPort b i
  exact ⟨j,ji,.inr ⟨k,jk.symm,(hb k ki).symm.trans ((congrArg (X.port g) eq.symm).trans (hb j ji))⟩⟩
 by_cases safe:∃i,Safe X.o i
 ·obtain ⟨i,si⟩:=safe
  obtain ⟨f,hf,g,hg,fg,eq,off⟩:=seen si
  have alt {k:Fin q}{n:Ln}(on:n∈X.s k):k=f ∨ k=g:=eitherCarrier cap hf hg fg (mem on)
  obtain ⟨j,ji,sj⟩:=many (i:=i) (g:=g) (by
   intro j ji
   obtain ⟨n,nj,ni⟩:=(geometry.2.1 i j ji.symm).1
   obtain ⟨m,mn,mi⟩:=geometry.2.2 i n
   apply X.usePort j n nj g (off n ni) _ ⟨m,off m mi,mn⟩
   intro k nk;exact (alt nk).resolve_left (fun same=>ni (eq ▸ (same ▸ nk))))
  obtain ⟨u,hu,_,_,_,uj,_⟩:=seen sj
  obtain ⟨n,nj,ni⟩:=(geometry.2.1 i j ji.symm).1
  have ug:u=g:=(eitherCarrier cap hf hg fg hu).resolve_left (fun uu=>by
   apply ni;rw [←eq,←uu,uj];exact nj)
  subst u
  obtain ⟨z,zi,zj⟩:=(geometry.2.1 i j ji.symm).2
  exact zj (uj ▸ off z zi)
 ·have internal(i:Vtx):X.o i≠Fin.last q:=fun eq=>safe ⟨i,.inl eq⟩
  have inject:Function.Injective X.o:=by
   intro i j eq;by_contra ne;exact safe ⟨i,.inr ⟨j,(fun e=>ne e.symm),eq.symm⟩⟩
  let owners:=univ.image X.o
  let live:=H.image Fin.castSucc
  have sep:Disjoint owners live:=by
   rw [Finset.disjoint_left];intro w wo wl
   obtain ⟨i,_,rfl⟩:=mem_image.mp wo;obtain ⟨f,fh,fe⟩:=mem_image.mp wl
   obtain ⟨n,nf⟩:=(mem_filter.mp fh).2;rw [X.blank i f fe.symm] at nf;exact notMem_empty n nf
  have sub:owners∪live⊆univ.erase (Fin.last q):=by
   intro w wm;apply mem_erase.mpr ⟨?_,mem_univ _⟩
   rcases mem_union.mp wm with m|m
   ·obtain ⟨i,_,rfl⟩:=mem_image.mp m;exact internal i
   ·obtain ⟨f,_,rfl⟩:=mem_image.mp m;exact Fin.castSucc_ne_last _
  have card:=card_le_card sub
  rw [card_union_of_disjoint sep,card_erase_of_mem (mem_univ _),card_univ] at card
  have ocard:owners.card=4:=by rw [card_image_of_injective _ inject,card_univ];rfl
  have lcard:live.card=H.card:=card_image_of_injective H (Fin.castSucc_injective q)
  have fin:Fintype.card (Fin (q+1))=q+1:=Fintype.card_fin _
  have one:H.card≤1:=by omega
  obtain ⟨g,ng⟩:=X.active 0
  have only {n:Ln}{f:Fin q}(on:n∈X.s f):f=g:=card_le_one.mp one _ (mem on) _ (mem ng)
  have all(n:Ln):n∈X.s g:=by obtain ⟨f,on⟩:=X.active n;exact only on ▸ on
  obtain ⟨j,_,sj⟩:=many (i:=0) (g:=g) (by
   intro j _;obtain ⟨n,nj⟩:=(geometry.1 j).1
   obtain ⟨m,mn,_⟩:=geometry.2.2 j n
   exact X.usePort j n nj g (all n) (fun _=>only) ⟨m,all m,mn⟩)
  exact safe ⟨j,sj⟩
end
section
open Finset Surplus Selective
noncomputable section
set_option maxHeartbeats 0 in
theorem fano:
 (∀i:Vtx,vertex i∈({0,1,2,5}:S0)∧cut i (vertex i)=true) ∧
 (∀i:Vtx,∀a b:F0,aQ a b=true→cut i a=true→cut i b=false) ∧
 (∀i j:Vtx,i≠j→∃k:F0,aQ (vertex j) k=true∧cut i k=true) ∧
 (∀n:Ln,∃i j:Vtx,vertex i≠vertex j∧n∈star i∧n∈star j) ∧
 (∀i:Vtx,∀n:Ln,n∉star i→cut i (label n)=true)∧Function.Injective label:=by
 unfold Function.Injective;decide +kernel
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem positiveCount {D:aJ}(h:a9 14 D)(hd:be D)(size:D.length=27)
  (sub:({0,1,2,5}:S0)⊆aN 14 D)(small:(aN 14 D).card≤5):bu 14 D+3≤(aN 14 D).card:=by
 classical
 obtain ⟨b,hb⟩:=dB bn h.1 (bl hd)
 obtain ⟨pos,ord⟩:=ordered_features h size hb
 let q:=(aN 14 D).card
 let T:=compile h hb pos
 have V:=validFor h hd hb pos ord
 let s (f:Fin q):Finset Ln:=univ.filter (fun n=>singletonAt T f (label n)=true)
 let o (i:Vtx):Fin (q+1):=T.host (Fin.castAdd q (vertex i),0)
 let port (f:Fin q)(u:Fin 2):=T.host (Fin.natAdd 14 f,u)
 have mark(i:Vtx):vertex i∈aN 14 D:=sub (fano.1 i).1
 have sig {f:Fin q}{n:Ln}:n∈s f ↔ singletonAt T f (label n)=true:=by simp [s]
 have edge {i:Vtx}{n:Ln}(mem:n∈star i):aH (vertex i) (label n):=(aK ..).mp (mem_filter.mp mem).2
 have covered(n:Ln):∃f,n∈s f:=by
  obtain ⟨i,j,ij,ni,nj⟩:=fano.2.2.2.1 n
  obtain ⟨f,on⟩:=(pair_profiles h hd hb pos ord (mark i) (mark j) ij (edge ni) (edge nj)).1
  exact ⟨f,sig.mpr on⟩
 let model:Data q:=by
  refine ⟨s,o,port,covered,?_,?_,?_⟩
  ·intro i f atSite
   apply eq_empty_of_forall_notMem
   intro n mem
   have quiet:=(V.located _ (mark i)).2.2.2.2 (label n)
   change T.value (o i) _ =false at quiet
   rw [atSite] at quiet
   exact Bool.noConfusion ((sig.mp mem).symm.trans quiet)
  ·intro i safe n ni
   obtain ⟨g,on⟩:=covered n
   have posN:∃f,singletonAt T f (label n)=true:=⟨g,sig.mp on⟩
   have ind:¬eA (cut i):=by
    rintro yes;obtain ⟨u,v,e,a,b⟩:=(f5 _).mp yes
    have no:=fano.2.1 i u v ((aK ..).mpr e) a;rw [b] at no;contradiction
   have req:∃f,singletonAt T f (label n)=true ∧ ∀z:F0,cut i z=true→singletonAt T f z=false:=by
    rcases safe with root|⟨j,ji,owner⟩
    ·exact root_comparison_profile h hd hb pos ord (mark i) (edge ni) (congrArg Fin.val root) _ ind (fano.1 i).2 posN
    obtain ⟨k,e,yes⟩:=fano.2.2.1 i j ji.symm
    exact shared_comparison_profile h hd hb pos ord (mark i) (mark j) (edge ni) (congrArg Fin.val owner.symm) _ ind (fano.1 i).2 ⟨k,(aK ..).mp e,yes⟩ posN
   obtain ⟨f,yes,no⟩:=req
   refine ⟨f,sig.mpr yes,?_⟩
   intro m mm;by_contra bad
   exact Bool.noConfusion ((sig.mp mm).symm.trans (no (label m) (fano.2.2.2.2.1 i m bad)))
  ·rintro i n ni f hit uniq ⟨m,hm,mn⟩
   obtain ⟨k,atI⟩:=uniqueMixedPort h hd hb pos ord (mark i) (edge ni) (sig.mp hit) (fun g yes=>uniq g (sig.mpr yes))
    ⟨label m,(fun eq=>mn (fano.2.2.2.2.2 eq)),sig.mp hm⟩
   exact ⟨k,Fin.ext atI⟩
 by_contra lack
 let blank:=univ.filter (fun f:Fin q=>∀z:F0,singletonAt T f z=false)
 have count:blank.card=bu 14 D:=V.emptyCount
 have dis:carriers s⊆univ\blank:=by
  intro f yes;apply mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro zero;obtain ⟨n,hit⟩:=(mem_filter.mp yes).2
  exact Bool.noConfusion ((sig.mp hit).symm.trans ((mem_filter.mp zero).2 (label n)))
 have bound:=card_le_card dis
 rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,count] at bound
 apply impossible model small
 change (carriers s).card≤2
 dsimp [q] at bound;omega
end
end
end Fano.Holes.Physical.QuadPorts
end
section
namespace Fano.Holes.Physical
open Finset Surplus Selective Selective.Five
theorem quadrangle {D:aJ}(h:a9 14 D)(hD:be D)(size:D.length=27)
  (sub:({0,1,2,5}:S0)⊆aN 14 D)(small:(aN 14 D).card≤5):False:=by
 have pts:∀x∈quad,pt x∈({0,1,2,5}:S0):=by decide +kernel
 obtain ⟨P,A,empty,budget⟩:=actualData h hD size quad (fun x hx=>sub (pts x hx))
 have z:bu 14 D+3≤(aN 14 D).card:=QuadPorts.positiveCount h hD size sub small
 exact quadrangle_impossible A ⟨A.empty.card,by omega⟩ (le_refl _) (by simpa using budget.le.trans small)
theorem quadFour {D:aJ}(h:a9 14 D)(hD:be D)(size:D.length=27)
  (ident:aN 14 D=({0,1,2,5}:S0)):False:=quadrangle h hD size (by rw[ident]) (by rw[ident];decide)
theorem mixedFive {D:aJ}(h:a9 14 D)(hD:be D)(size:D.length=27)
  (ident:aN 14 D=({0,1,2,5,11}:S0)):False:=quadrangle h hD size (by rw[ident];decide) (by rw[ident];decide)
end Fano.Holes.Physical
end
namespace GateLowerBound
theorem excludeCertified {D:Dag}{S:o}(hd:ai 14 D)(cd:_B.aq D)(len:D.length=27)
  (eq:aa 14 D=S)(deny:∀ z (T:Fano.Holes.Tables S.card),¬Fano.Holes.Valid S z T):False:=by
 subst S
 obtain ⟨T,v⟩:=finiteWitnessOfDag hd cd len
 exact deny _ T v
theorem integratedLowerBound:
  ¬∃ C:PEqualNP.CircuitLowerBounds.Circuit,C.size≤27∧layout C∧computes C ∧
   ∀ s:Bool,∃ w:ℕ→ℕ,w (zeroInput s)=0∧w (oneInput s)≤1∧2≤w C.output∧weightRules C w:=by
 rintro ⟨C,small,shape,correct,weights⟩
 obtain ⟨D,hd,cd,len,mem⟩:=canonicalDagOfCircuit shape correct small weights
 simp only [finiteFamily,List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
 ·exact excludeCertified hd cd len eq (fun _ _=>SchemaQ0Packed.excludes)
 ·exact excludeCertified hd cd len eq (fun _ _=>SchemaQ1Packed.excludes)
 ·exact excludeCertified hd cd len eq (fun _ _=>SchemaQ2SamePacked.excludes)
 ·exact excludeCertified hd cd len eq (fun _ _=>SchemaQ2MixedPacked.excludes)
 ·exact excludeCertified hd cd len eq (fun _ _=>SchemaQ3PurePacked.excludes)
 ·exact Fano.Holes.Physical.pencilClosed hd cd len eq
 ·exact Fano.Holes.Physical.mixedSevenClosed hd cd len eq
 ·exact Fano.Holes.Physical.ZeroCheck.linePlusOneClosed hd cd len eq
 ·exact Fano.Holes.Physical.quadFour hd cd len eq
 ·exact Fano.Holes.Physical.Short3.threeOneClosed hd cd len eq
 ·exact Fano.Holes.Physical.Positive22.mixedClosed hd cd len eq
 ·exact pureShoreElim hd cd len eq
 ·exact Fano.Holes.Physical.mixedFive hd cd len eq
end GateLowerBound
end PEqualNP.Outside.L_meta_11158

theorem PEqualNP.Outside.L_meta_11158 : (¬ (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (27 : ℕ) ∧ (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (14 : ℕ) + x2 ∧ x6 < (14 : ℕ) + x2) ∧ (∀ (x2 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x2) = Bool.true ↔ ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)), (x3 = x4 ∨ x3 = x4 + (1 : Fin (7 : ℕ)) ∨ x3 = x4 + (3 : Fin (7 : ℕ))) ∧ x2 (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (7 : ℕ) x4) = Bool.true) ∧ ∀ (x2 : Bool), ∃ (x3 : ℕ → ℕ), x3 (if x2 = Bool.true then (0 : ℕ) else (7 : ℕ)) = (0 : ℕ) ∧ x3 (if x2 = Bool.true then (7 : ℕ) else (0 : ℕ)) ≤ (1 : ℕ) ∧ (2 : ℕ) ≤ x3 x1.output ∧ ∀ (x4 : ℕ) (x5 : PEqualNP.CircuitLowerBounds.Gate) (x6 x7 : ℕ), x1.gates[x4]? = Option.some x5 → x5.inputs = [x6, x7] → (x5.op = PEqualNP.CircuitLowerBounds.GateOp.and → x3 ((14 : ℕ) + x4) ≤ x3 x6 + x3 x7) ∧ (x5.op = PEqualNP.CircuitLowerBounds.GateOp.or → x3 ((14 : ℕ) + x4) ≤ Min.min (x3 x6) (x3 x7)))) := by
  exact PEqualNP.Outside.L_meta_11158.GateLowerBound.integratedLowerBound
