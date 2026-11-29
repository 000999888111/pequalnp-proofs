import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32581_aux.Writer
namespace Lib
abbrev CPTs (f:List Bool → List Bool):Prop:=PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f
end Lib
section
namespace Lib.Machines
open Turing
theorem d43 {σ : Type} (f : σ → Option σ) (n:ℕ) :
    (flip bind f)^[n] none=none:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply];exact ih
theorem d59 {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h:∀ c c',f c=some c' → g (emb c)=some (emb c')) :
    ∀ (n:ℕ) (a b : σ),(flip bind f)^[n] (some a)=some b →
      (flip bind g)^[n] (some (emb a))=some (emb b):=by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have:a=b:=Option.some.inj hab
    rw [this];rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa:f a with
    | none =>
      have e:flip bind f (some a)=none:=hfa
      rw [e,d43] at hab
      exact absurd hab (by simp)
    | some c =>
      have e:flip bind f (some a)=some c:=hfa
      have e':flip bind g (some (emb a))=some (emb c):=h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab
section pushes
variable {K:Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
def pushes:TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q=>pushes q+1
  | .peek _ _ q=>pushes q
  | .pop _ _ q=>pushes q
  | .load _ q=>pushes q
  | .branch _ q₁ q₂=>max (pushes q₁) (pushes q₂)
  | .goto _=>0
  | .halt=>0
theorem d58 (q:TM2.Stmt Γ Λ σ) (v : σ) (S:∀ k,List (Γ k)) (k:K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length+pushes q:=by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases h:k=k'
    · subst h
      rw [Function.update_self,List.length_cons];omega
    · rw [Function.update_of_ne h];omega
  | peek k' f q ih=>exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases h:k=k'
    · subst h
      rw [Function.update_self,List.length_tail];omega
    · rw [Function.update_of_ne h]
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux,pushes]
    cases f v
    · exact (ih₂ v S).trans (by have:=le_max_right (pushes q₁) (pushes q₂);omega)
    · exact (ih₁ v S).trans (by have:=le_max_left (pushes q₁) (pushes q₂);omega)
  | goto f=>simp [TM2.stepAux,pushes]
  | halt=>simp [TM2.stepAux,pushes]
end pushes
noncomputable def maxPush (tm:FinTM2):ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l=>pushes (tm.m l)
theorem d86 (tm:FinTM2) (c c':TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h:TM2.step tm.m c=some c') (k:tm.K) :
    (c'.stk k).length ≤ (c.stk k).length+maxPush tm:=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    refine (d58 _ _ _ _).trans ?_
    have:pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f:=fun l=>pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this
theorem d67 (tm:FinTM2) (k:tm.K) :
    ∀ (n:ℕ) (a b:TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a)=some b →
      (b.stk k).length ≤ (a.stk k).length+maxPush tm * n:=by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have:a=b:=Option.some.inj hab
    rw [this];simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa:TM2.step tm.m a with
    | none =>
      have e:flip bind (TM2.step tm.m) (some a)=none:=hfa
      rw [e,d43] at hab
      exact absurd hab (by simp)
    | some c =>
      have e:flip bind (TM2.step tm.m) (some a)=some c:=hfa
      rw [e] at hab
      have h1:=ih c b hab
      have h2:=d86 tm a c hfa k
      rw [Nat.mul_succ];omega
theorem d4 (tm:FinTM2) (s:List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main,tm.initialState,Function.update (fun _=>[]) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ):=by
  unfold initList
  congr 1
  funext k
  by_cases h:k=tm.k₀
  · subst h;simp
  · simp [h]
theorem d5 (tm:FinTM2) (s:List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none,tm.initialState,Function.update (fun _=>[]) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ):=by
  unfold haltList
  congr 1
  funext k
  by_cases h:k=tm.k₁
  · subst h;simp
  · simp [h]
theorem d37 (p:Polynomial ℕ) {x y:ℕ} (h:x ≤ y):p.eval x ≤ p.eval y:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add,Polynomial.eval_add];exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial,Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
def d60:List Bool → TM2.Stmt (fun _:Unit=>Bool) Unit Bool
  | [] => .halt
  | a :: l => .push () (fun _=>a) (d60 l)
def d3 (l:List Bool):Unit → TM2.Stmt (fun _:Unit=>Bool) Unit Bool :=
  fun _ => .pop () (fun _ o=>o.isSome)
    (.branch (fun s=>s)
      (.load (fun _=>false) (.goto fun _=>()))
      (d60 l.reverse))
def d20 (l:List Bool):FinTM2 where
  K:=Unit
  k₀:=()
  k₁:=()
  Γ _:=Bool
  Λ := Unit
  main:=()
  σ := Bool
  initialState:=false
  m:=d3 l
abbrev CLCfg:Type:=TM2.Cfg (fun _:Unit=>Bool) Unit Bool
theorem d17 (S T:List Bool) :
    Function.update (fun _:Unit=>S) () T=fun _=>T:=by
  funext k
  simp
theorem d42 (l:List Bool) (v:Bool) (S:List Bool) :
    TM2.stepAux (d60 l) v (fun _:Unit=>S) =
      (⟨none,v,fun _=>l.reverse++S⟩:CLCfg):=by
  induction l generalizing S with
  | nil=>rfl
  | cons a l ih =>
    simp only [d60,TM2.stepAux]
    rw [d17,ih]
    simp
theorem d64 (l:List Bool) (x:Bool) (a:List Bool) :
    TM2.step (d3 l) (⟨some (),false,fun _=>x :: a⟩:CLCfg) =
      some ⟨some (),false,fun _=>a⟩:=by
  simp only [TM2.step,d3,TM2.stepAux]
  rw [d17]
  simp
theorem d76 (l:List Bool) :
    TM2.step (d3 l) (⟨some (),false,fun _=>[]⟩:CLCfg) =
      some ⟨none,false,fun _=>l⟩:=by
  simp only [TM2.step,d3,TM2.stepAux]
  rw [d17]
  simp only [List.head?_nil,Option.isSome_none,Bool.cond_false,List.tail_nil]
  rw [d42]
  simp
theorem d63 (l:List Bool) (a:List Bool) :
    (flip bind (TM2.step (d3 l)))^[a.length+1]
        (some (⟨some (),false,fun _=>a⟩:CLCfg)) =
      some ⟨none,false,fun _=>l⟩:=by
  induction a with
  | nil=>exact d76 l
  | cons x a ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d3 l))
        (some (⟨some (),false,fun _=>x :: a⟩:CLCfg)) =
        some ⟨some (),false,fun _=>a⟩:=d64 l x a
    rw [e,ih]
theorem d75 (l:List Bool) (a:List Bool) :
    (flip bind (TM2.step (d3 l)))^[a.length+1]
        (some (initList (d20 l) a))=some (haltList (d20 l) l):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (d3 l)))^[a.length+1]
    (some c)) (d4 (d20 l) a)).trans
    (Eq.trans ?_ (congrArg some (d5 (d20 l) l)).symm)
  show (flip bind (TM2.step (d3 l)))^[a.length+1]
    (some (⟨some (),false,Function.update (fun _=>[]) () a⟩:CLCfg)) =
    some (⟨none,false,Function.update (fun _=>[]) () l⟩:CLCfg)
  rw [d17,d17]
  exact d63 l a
theorem d11 (l:List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x:List Bool=>x)
      (fun x:List Bool=>x) (fun _:List Bool=>l)) :=
  ⟨{
    tm:=d20 l
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.X+1
    outputsFun:=fun a =>
      { steps:=a.length+1
        evals_in_steps:=by
          have hm:∀ l:List Bool,List.map (Equiv.refl Bool).invFun l=l:=fun l=>by simp
          exact (congrArg (fun x=>(flip bind (TM2.step (d3 l)))^[a.length+1]
            (some (initList (d20 l) x))) (hm a)).trans
            ((d75 l a).trans
              (congrArg (fun x=>some (haltList (d20 l) x)) (hm l).symm))
        steps_le_m:=by simp } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
section update
variable {ι : Type} [DecidableEq ι] {β : ι → Type}
theorem d51 (E:∀ i,β i) {a b c : ι} (hab:a≠b) (hac:a≠c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z:=by
  rw [Function.update_comm hac.symm,Function.update_comm hab.symm,Function.update_idem]
theorem d50 (E:∀ i,β i) {a b c : ι} (hbc:b≠c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z:=by
  rw [Function.update_comm hbc.symm,Function.update_idem]
end update
variable (M1 M2:FinTM2)
abbrev CK:Type:=Option (M1.K ⊕ M2.K)
abbrev CΓ : CK M1 M2 → Type
  | none=>M2.Γ M2.k₀
  | some (Sum.inl k)=>M1.Γ k
  | some (Sum.inr k)=>M2.Γ k
abbrev CΛ : Type:=M1.Λ ⊕ M2.Λ ⊕ Bool
abbrev Cσ : Type:=M1.σ × M2.σ × Option (M2.Γ M2.k₀)
variable {M1 M2}
def tr1:TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s=>f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o=>(f s.1 o,s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o=>(f s.1 o,s.2)) (tr1 q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr (Sum.inr false))
def tr2:TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s=>f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o=>(s.1,f s.2.1 o,s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o=>(s.1,f s.2.1 o,s.2.2)) (tr2 q)
  | .load a q => .load (fun s=>(s.1,a s.2.1,s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s=>Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt
variable (M1 M2)
def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _=>Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o=>(s.1,s.2.1,o.map φ))
      (.branch (fun s=>s.2.2.isSome)
        (.push none (fun s=>s.2.2.getD d) (.goto fun _=>Sum.inr (Sum.inr false)))
        (.goto fun _=>Sum.inr (Sum.inr true)))
def tB:Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _=>Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o=>(s.1,s.2.1,o))
      (.branch (fun s=>s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s=>s.2.2.getD d)
          (.goto fun _=>Sum.inr (Sum.inr true)))
        (.goto fun _=>Sum.inr (Sum.inl M2.main)))
def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l=>tr1 (M1.m l)
  | Sum.inr (Sum.inl l)=>tr2 (M2.m l)
  | Sum.inr (Sum.inr false)=>tA M1 M2 φ d
  | Sum.inr (Sum.inr true)=>tB M1 M2 d
def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀)):FinTM2 :=
  haveI:=M1.kFin
  haveI:=M2.kFin
  haveI:=M1.ΛFin
  haveI:=M2.ΛFin
  haveI:=M1.σFin
  haveI:=M2.σFin
  haveI:=M2.Γk₀Fin
  { K:=CK M1 M2
    k₀:=some (Sum.inl M1.k₀)
    k₁:=some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main:=Sum.inl M1.main
    σ := Cσ M1 M2
    initialState:=(M1.initialState,M2.initialState,none)
    Γk₀Fin:=M1.Γk₀Fin
    m:=prog M1 M2 φ d }
variable {M1 M2}
def d49 (S:∀ k,List (M1.Γ k)):∀ k,List (CΓ M1 M2 k)
  | none=>[]
  | some (Sum.inl k)=>S k
  | some (Sum.inr _)=>[]
def d48 (S:∀ k,List (M2.Γ k)):∀ k,List (CΓ M1 M2 k)
  | none=>[]
  | some (Sum.inl _)=>[]
  | some (Sum.inr k)=>S k
theorem d13 (S:∀ k,List (M1.Γ k)) (k:M1.K) (x:List (M1.Γ k)) :
    (d49 (Function.update S k x):∀ k,List (CΓ M1 M2 k)) =
      Function.update (d49 S) (some (Sum.inl k)) x:=by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)];rfl
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j=x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j=S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];rfl
theorem d12 (S:∀ k,List (M2.Γ k)) (k:M2.K) (x:List (M2.Γ k)) :
    (d48 (Function.update S k x):∀ k,List (CΓ M1 M2 k)) =
      Function.update (d48 S) (some (Sum.inr k)) x:=by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j=x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j=S j
      rw [Function.update_of_ne h]
theorem d56 :
    (d49 (fun _=>[]):∀ k,List (CΓ M1 M2 k))=fun _=>[]:=by
  funext j;rcases j with _ | j | j <;> rfl
theorem d55 :
    (d48 (fun _=>[]):∀ k,List (CΓ M1 M2 k))=fun _=>[]:=by
  funext j;rcases j with _ | j | j <;> rfl
def emb1 (w:M2.σ × Option (M2.Γ M2.k₀)) (c:TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl),(c.var,w),d49 c.stk⟩
def emb2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (c:TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l=>Sum.inr (Sum.inl l)),(u,c.var,b),d48 c.stk⟩
theorem sim1 (w:M2.σ × Option (M2.Γ M2.k₀)) (q:TM2.Stmt M1.Γ M1.Λ M1.σ) (v:M1.σ)
    (S:∀ k,List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v,w):Cσ M1 M2) (d49 S)=emb1 w (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [d13] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [d13] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem sim2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (q:TM2.Stmt M2.Γ M2.Λ M2.σ) (v:M2.σ)
    (S:∀ k,List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u,v,b):Cσ M1 M2) (d48 S)=emb2 u b (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [d12] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [d12] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀))
theorem step1 (w:M2.σ × Option (M2.Γ M2.k₀)) (c c':TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h:TM2.step M1.m c=some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c)=some (emb1 w c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)
theorem step2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (c c':TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h:TM2.step M2.m c=some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c)=some (emb2 u b c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)
def st (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)):∀ k,List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _=>[])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u
theorem st_fst (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁))=l:=by
  unfold st
  rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp),Function.update_self]
theorem st_snd (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) none=t:=by
  unfold st
  rw [Function.update_of_ne (by simp),Function.update_self]
theorem st_thd (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))=u:=by
  unfold st
  rw [Function.update_self]
theorem d66 (l l':List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l'=st l' t u :=
  d51 _ (by simp) (by simp) _ _ _ _
theorem d41 (l:List (M1.Γ M1.k₁)) (t t' u:List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) none t'=st l t' u :=
  d50 _ (by simp) _ _ _ _
theorem d90 (l:List (M1.Γ M1.k₁)) (t u u':List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u'=st l t u' :=
  Function.update_idem _ _ _
theorem d79 (l:List (M1.Γ M1.k₁)) :
    (st l [] []:∀ k,List (CΓ M1 M2 k)) =
      Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l:=by
  unfold st
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp)]
theorem st_end (u:List (M2.Γ M2.k₀)) :
    (st [] [] u:∀ k,List (CΓ M1 M2 k)) =
      Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u:=by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
variable {M1 M2:FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)
abbrev CCfg (M1 M2:FinTM2):Type:=TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
theorem d89 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (x:M1.Γ M1.k₁) (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st (x :: l) t u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)),(v1,v2,some (φ x)),st l (φ x :: t) u⟩:=by
  simp only [TM2.step,prog,tA,TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons,List.tail_cons,Option.map_some,Option.isSome_some,Bool.cond_true,
    Option.getD_some]
  rw [d66,st_snd,d41]
theorem d105 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st [] t u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,none),st [] t u⟩:=by
  simp only [TM2.step,prog,tA,TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil,List.tail_nil,Option.map_none,Option.isSome_none,Bool.cond_false]
  rw [d66]
theorem d88 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (x:M2.Γ M2.k₀) (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] (x :: t) u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,some x),st [] t (x :: u)⟩:=by
  simp only [TM2.step,prog,tB,TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.getD_some]
  rw [d41,st_thd,d90]
theorem d104 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] [] u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),st [] [] u⟩:=by
  simp only [TM2.step,prog,tB,TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [d41]
theorem loopA (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (u:List (M2.Γ M2.k₀)) :
    ∀ (l:List (M1.Γ M1.k₁)) (t:List (M2.Γ M2.k₀)) (b:Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length+1]
          (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st l t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,none),st [] ((l.map φ).reverse++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t b;exact d105 φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st (x :: l) t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)),(v1,v2,some (φ x)),st l (φ x :: t) u⟩ :=
      d89 φ dd v1 v2 b x l t u
    rw [e,ih]
    simp
theorem loopB (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) :
    ∀ (t u:List (M2.Γ M2.k₀)) (b:Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length+1]
          (some (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),st [] [] (t.reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u b;exact d104 φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] (x :: t) u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,some x),st [] t (x :: u)⟩ :=
      d88 φ dd v1 v2 b x t u
    rw [e,ih]
    simp
theorem d120 (d:Option (M2.Γ M2.k₀)) (hd:d=none → IsEmpty (M2.Γ M2.k₀))
    (v1:M1.σ) (v2:M2.σ) (o:List (M1.Γ M1.k₁)) :
    ∃ n,n ≤ 2 * o.length+2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,none),
            Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),
          Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩:=by
  cases d with
  | none =>
    have:=hd rfl
    have ho:o=[]:=by
      cases o with
      | nil=>rfl
      | cons x _=>exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1,by omega,?_⟩
    show some _=some _
    simp only [prog,tA,TM2.stepAux,List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl,Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse++[]).length+1+(o.length+1),by simp;omega,?_⟩
    rw [Function.iterate_add_apply,← d79,loopA,loopB,← st_end]
    simp
theorem d114 (d:Option (M2.Γ M2.k₀)) (i:List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState,none) (initList M1 i)=initList (comp M1 M2 φ d) i:=by
  rw [d4]
  refine Eq.trans ?_ (d4 (comp M1 M2 φ d) i).symm
  show (⟨_,_,d49 _⟩:CCfg M1 M2)=_
  rw [d13,d56]
  rfl
theorem d115 (w:M2.σ × Option (M2.Γ M2.k₀)) (o:List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)),(M1.initialState,w),
        Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2):=by
  rw [d5]
  show (⟨_,_,d49 _⟩:CCfg M1 M2)=_
  rw [d13,d56]
  rfl
theorem d112 (u:M1.σ) (i:List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)),(u,M2.initialState,none),
        Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2):=by
  rw [d4]
  show (⟨_,_,d48 _⟩:CCfg M1 M2)=_
  rw [d12,d55]
  rfl
theorem d113 (d:Option (M2.Γ M2.k₀)) (o:List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o)=haltList (comp M1 M2 φ d) o:=by
  rw [d5]
  refine Eq.trans ?_ (d5 (comp M1 M2 φ d) o).symm
  show (⟨_,_,d48 _⟩:CCfg M1 M2)=_
  rw [d12,d55]
  rfl
theorem d136 (d:Option (M2.Γ M2.k₀)) (hd:d=none → IsEmpty (M2.Γ M2.k₀))
    (i:List (M1.Γ M1.k₀)) (o1:List (M1.Γ M1.k₁)) (o2:List (M2.Γ M2.k₁)) (s1 s2:ℕ)
    (h1:(flip bind (TM2.step M1.m))^[s1] (some (initList M1 i))=some (haltList M1 o1))
    (h2:(flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n,n ≤ s1+(2 * o1.length+2)+s2∧o1.length ≤ i.length+maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2):=by
  have p1:=d59 (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState,none)) (step1 φ d _) s1 _ _ h1
  rw [d114 φ d,d115] at p1
  obtain ⟨nt,hnt,pt⟩:=d120 φ d hd M1.initialState M2.initialState o1
  have p2:=d59 (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [d112,d113 φ d] at p2
  refine ⟨s2+(nt+s1),by omega,?_,?_⟩
  · have:=d67 M1 M1.k₁ s1 _ _ h1
    rw [d5,d4] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h:M1.k₁=M1.k₀
    · rw [h,Function.update_self]
    · rw [Function.update_of_ne h];simp
  · rw [Function.iterate_add_apply,Function.iterate_add_apply,p1,pt,p2]
    rfl
theorem d77 {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1:TM2ComputableInPolyTime ea eb f)
    (c2:TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a=>g (f a))):=by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x=>c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d:Option (c2.tm.Γ c2.tm.k₀) :=
    if h:Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd:d=none → IsEmpty (c2.tm.Γ c2.tm.k₀):=by
    intro h
    by_cases hn:Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d,hn] at h
    · exact not_nonempty_iff.mp hn
  let T:Polynomial ℕ :=
    c1.time+(Polynomial.C 2 * (Polynomial.X+Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X+Polynomial.C (maxPush c1.tm) * c1.time)
  have key:∀ a,∃ n,n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))):=by
    intro a
    have r1:=c1.outputsFun a
    have r2:=c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)):=by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y))=_
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2:(flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))):=by
      rw [hφ];exact r2.evals_in_steps
    obtain ⟨n,hn,hlen,hrun⟩:=d136 φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n,hn.trans ?_,hrun⟩
    have b1:=r1.steps_le_m
    have b2:=r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul:maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time:=Nat.mul_le_mul_left _ b1
    have b3:Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length+maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time:=d37 _ (by omega)
    simp only [T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,List.length_map]
    omega
  exact ⟨{
    tm:=comp c1.tm c2.tm φ d
    inputAlphabet:=c1.inputAlphabet
    outputAlphabet:=c2.outputAlphabet
    time:=T
    outputsFun:=fun a =>
      ⟨⟨Classical.choose (key a),(Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
variable {Γ₀ Γ₁:Type}
abbrev FΓ (Γ₀ Γ₁:Type):Option Bool → Type
  | some false => Γ₀
  | none=>Option Γ₀
  | some true => Γ₁
def fmProg (φ : Γ₀ → Option Γ₁) (d:Option Γ₁):Bool → TM2.Stmt (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
  | false =>
    .pop (some false) (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push none (fun s=>s) (.goto fun _=>false))
        (.goto fun _=>true))
  | true =>
    .pop none (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.branch (fun s=>(s.bind φ).isSome)
          (match d with
            | some dd => .push (some true) (fun s=>(s.bind φ).getD dd) (.goto fun _=>true)
            | none => .goto fun _=>true)
          (.goto fun _=>true))
        .halt)
def fm [Fintype Γ₀] (φ : Γ₀ → Option Γ₁) (d:Option Γ₁):FinTM2 where
  K:=Option Bool
  k₀:=some false
  k₁:=some true
  Γ := FΓ Γ₀ Γ₁
  Λ := Bool
  main:=false
  σ := Option Γ₀
  initialState:=none
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=fmProg φ d
def fst3 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁):∀ k,List (FΓ Γ₀ Γ₁ k) :=
  Function.update (Function.update (Function.update (fun _=>[])
    (some false) l) none t) (some true) u
theorem d99 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u (some false)=l:=by
  unfold fst3
  rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp),Function.update_self]
theorem d81 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u none=t:=by
  unfold fst3
  rw [Function.update_of_ne (by simp),Function.update_self]
theorem d131 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u (some true)=u:=by
  unfold fst3
  rw [Function.update_self]
theorem d47 (l l':List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (fst3 l t u) (some false) l'=fst3 l' t u :=
  d51 _ (by simp) (by simp) _ _ _ _
theorem d27 (l:List Γ₀) (t t':List (Option Γ₀)) (u:List Γ₁) :
    Function.update (fst3 l t u) none t'=fst3 l t' u :=
  d50 _ (by simp) _ _ _ _
theorem d82 (l:List Γ₀) (t:List (Option Γ₀)) (u u':List Γ₁) :
    Function.update (fst3 l t u) (some true) u'=fst3 l t u' :=
  Function.update_idem _ _ _
theorem d98 (l:List Γ₀) :
    (fst3 l [] []:∀ k,List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (FΓ Γ₀ Γ₁ k)) (some false) l:=by
  unfold fst3
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp)]
theorem d132 (u:List Γ₁) :
    (fst3 [] [] u:∀ k,List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (FΓ Γ₀ Γ₁ k)) (some true) u:=by
  unfold fst3
  congr 1
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
abbrev FCfg (Γ₀ Γ₁:Type):Type:=TM2.Cfg (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
variable (φ : Γ₀ → Option Γ₁) (d:Option Γ₁)
theorem d134 (b:Option Γ₀) (x : Γ₀) (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false,b,fst3 (x :: l) t u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some false,some x,fst3 l (some x :: t) u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d99]
  simp only [List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rw [d47,d81,d27]
theorem d164 (b:Option Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false,b,fst3 [] t u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some true,none,fst3 [] t u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d99]
  simp only [List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [d47]
theorem d133 (hd:d=none → ∀ x,φ x=none) (b:Option Γ₀) (x : Γ₀)
    (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true,b,fst3 [] (some x :: t) u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some true,some x,fst3 [] t ((φ x).toList++u)⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d81]
  simp only [List.head?_cons,List.tail_cons,Option.join_some,Option.isSome_some,
    Bool.cond_true,Option.bind_some]
  rw [d27]
  cases hφ : φ x with
  | none=>simp
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some,Bool.cond_true,TM2.stepAux,
        Option.toList_some,List.singleton_append]
      rw [d131,d82]
      simp [hφ]
theorem d163 (b:Option Γ₀) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true,b,fst3 [] [] u⟩:FCfg Γ₀ Γ₁) =
      some ⟨none,none,fst3 [] [] u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d81]
  simp only [List.head?_nil,List.tail_nil,Option.join_none,Option.isSome_none,
    Bool.cond_false]
  rw [d27]
theorem d162 (u:List Γ₁) :
    ∀ (l:List Γ₀) (t:List (Option Γ₀)) (b:Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[l.length+1]
          (some (⟨some false,b,fst3 l t u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some true,none,fst3 [] (l.reverse.map some++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t b;exact d164 φ d b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (fmProg φ d))
        (some (⟨some false,b,fst3 (x :: l) t u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some false,some x,fst3 l (some x :: t) u⟩:=d134 φ d b x l t u
    rw [e,ih]
    simp
theorem d161 (hd:d=none → ∀ x,φ x=none) :
    ∀ (t:List Γ₀) (u:List Γ₁) (b:Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[t.length+1]
          (some (⟨some true,b,fst3 [] (t.map some) u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨none,none,fst3 [] [] ((t.filterMap φ).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u b;exact d163 φ d b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (fmProg φ d))
        (some (⟨some true,b,fst3 [] ((x :: t).map some) u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some true,some x,fst3 [] (t.map some) ((φ x).toList++u)⟩ :=
      d133 φ d hd b x (t.map some) u
    rw [e,ih]
    cases hφ : φ x <;> simp [hφ]
theorem fm_run [Fintype Γ₀] (hd:d=none → ∀ x,φ x=none) (l:List Γ₀) :
    (flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
        (some (initList (fm φ d) l))=some (haltList (fm φ d) (l.filterMap φ)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
    (some c)) (d4 (fm φ d) l)).trans
    (Eq.trans ?_ (congrArg some (d5 (fm φ d) (l.filterMap φ))).symm)
  show (flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
    (some (⟨some false,none,Function.update (fun _=>[]) (some false) l⟩:FCfg Γ₀ Γ₁)) =
    some (⟨none,none,Function.update (fun _=>[]) (some true) (l.filterMap φ)⟩:FCfg Γ₀ Γ₁)
  rw [Function.iterate_add_apply,← d98,d162,← d132]
  have:=d161 φ d hd l.reverse [] none
  rw [List.length_reverse] at this
  simpa [List.filterMap_reverse] using this
theorem d7 {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h:∀ a,eb (f a)=(ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:d=none → ∀ x,φ x=none:=by
    intro hdn x
    by_cases hn:Nonempty βΓ
    · simp [d,hn] at hdn
    · cases hφ : φ x with
      | none=>rfl
      | some y=>exact absurd ⟨y⟩ hn
  exact ⟨{
    tm:=fm φ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 2 * Polynomial.X+Polynomial.C 2
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=fm_run φ d hd (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (fmProg φ d)))^[(ea a).length+1 +
            ((ea a).length+1)] (some (initList (fm φ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
inductive TPK:Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq
instance:Fintype TPK :=
  Fintype.ofList [.inp,.t1,.t2,.t3,.out] (fun x=>by cases x <;> simp)
inductive TPL:Type
  | a | b | c | e
  deriving DecidableEq
instance:Fintype TPL :=
  Fintype.ofList [.a,.b,.c,.e] (fun x=>by cases x <;> simp)
variable {Γ₀ Γ₁:Type}
abbrev TPΓ (Γ₀ Γ₁:Type):TPK → Type
  | .inp => Γ₀
  | .t1=>Option Γ₀
  | .t2=>Option Γ₀
  | .t3=>Option Γ₀
  | .out => Γ₁
def d52 (φ : Γ₀ → Option Γ₁) (d:Option Γ₁) (lbl:TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s=>(s.bind φ).isSome)
    (match d with
      | some dd => .push .out (fun s=>(s.bind φ).getD dd) (.goto fun _=>lbl)
      | none => .goto fun _=>lbl)
    (.goto fun _=>lbl)
def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | .a =>
    .pop .inp (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push .t1 (fun s=>s) (.goto fun _ => .a))
        (.goto fun _ => .b))
  | .b =>
    .pop .t1 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.push .t2 (fun s=>s) (d52 φ₂ d .b))
        (.goto fun _ => .c))
  | .c =>
    .pop .t2 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.push .t3 (fun s=>s) (.goto fun _ => .c))
        (.goto fun _ => .e))
  | .e =>
    .pop .t3 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (d52 φ₁ d .e)
        .halt)
def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁):FinTM2 where
  K:=TPK
  k₀ := .inp
  k₁ := .out
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := .a
  σ := Option Γ₀
  initialState:=none
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=tpProg φ₁ φ₂ d
def st5 (l:List Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁):∀ k,List (TPΓ Γ₀ Γ₁ k)
  | .inp=>l
  | .t1=>a
  | .t2=>b
  | .t3=>c
  | .out=>u
theorem d54 (l l':List Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .inp l'=st5 l' a b c u:=by
  funext k;cases k <;> simp [st5]
theorem d31 (l:List Γ₀) (a a' b c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t1 a'=st5 l a' b c u:=by
  funext k;cases k <;> simp [st5]
theorem d30 (l:List Γ₀) (a b b' c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t2 b'=st5 l a b' c u:=by
  funext k;cases k <;> simp [st5]
theorem d29 (l:List Γ₀) (a b c c':List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t3 c'=st5 l a b c' u:=by
  funext k;cases k <;> simp [st5]
theorem d53 (l:List Γ₀) (a b c:List (Option Γ₀)) (u u':List Γ₁) :
    Function.update (st5 l a b c u) .out u'=st5 l a b c u':=by
  funext k;cases k <;> simp [st5]
theorem d106 (l:List Γ₀) :
    (st5 l [] [] [] []:∀ k,List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (TPΓ Γ₀ Γ₁ k)) .inp l:=by
  funext k;cases k <;> simp [st5]
theorem d151 (u:List Γ₁) :
    (st5 [] [] [] [] u:∀ k,List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (TPΓ Γ₀ Γ₁ k)) .out u:=by
  funext k;cases k <;> simp [st5]
abbrev TPCfg (Γ₀ Γ₁:Type):Type:=TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁)
theorem d127 (s:Option Γ₀) (x : Γ₀) (l:List Γ₀) (a b c:List (Option Γ₀))
    (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a,s,st5 (x :: l) a b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .a,some x,st5 l (some x :: a) b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d54,d31]
theorem d150 (s:Option Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a,s,st5 [] a b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .b,none,st5 [] a b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d54]
theorem d126 (hd:d=none → ∀ x,φ₂ x=none) (s:Option Γ₀) (x : Γ₀)
    (a b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b,s,st5 [] (some x :: a) b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .b,some x,st5 [] a (some x :: b) c ((φ₂ x).toList++u)⟩:=by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d31,d30,hφ]
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d31,d30,
        d53,hφ]
theorem d149 (s:Option Γ₀) (b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b,s,st5 [] [] b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .c,none,st5 [] [] b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d31]
theorem d125 (s:Option Γ₀) (x : Γ₀) (b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c,s,st5 [] [] (some x :: b) c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .c,some x,st5 [] [] b (some x :: c) u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d30,d29]
theorem d148 (s:Option Γ₀) (c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c,s,st5 [] [] [] c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .e,none,st5 [] [] [] c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d30]
theorem d124 (hd:d=none → ∀ x,φ₁ x=none) (s:Option Γ₀) (x : Γ₀)
    (c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e,s,st5 [] [] [] (some x :: c) u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .e,some x,st5 [] [] [] c ((φ₁ x).toList++u)⟩:=by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d29,hφ]
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d29,d53,hφ]
theorem d147 (s:Option Γ₀) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e,s,st5 [] [] [] [] u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨none,none,st5 [] [] [] [] u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d29]
theorem d146 (b c:List (Option Γ₀)) (u:List Γ₁) :
    ∀ (l:List Γ₀) (a:List (Option Γ₀)) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
          (some (⟨some .a,s,st5 l a b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .b,none,st5 [] (l.reverse.map some++a) b c u⟩:=by
  intro l
  induction l with
  | nil=>intro a s;exact d150 φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .a,s,st5 (x :: l) a b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .a,some x,st5 l (some x :: a) b c u⟩:=d127 φ₁ φ₂ d s x l a b c u
    rw [e,ih]
    simp
theorem d145 (hd:d=none → ∀ x,φ₂ x=none) (c:List (Option Γ₀)) :
    ∀ (t:List Γ₀) (b:List (Option Γ₀)) (u:List Γ₁) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .b,s,st5 [] (t.map some) b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .c,none,
          st5 [] [] (t.reverse.map some++b) c ((t.filterMap φ₂).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro b u s;exact d149 φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b,s,st5 [] ((x :: t).map some) b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .b,some x,st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList++u)⟩ :=
      d126 φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e,ih]
    cases hφ : φ₂ x <;> simp [hφ]
theorem d144 (u:List Γ₁) :
    ∀ (t:List Γ₀) (c:List (Option Γ₀)) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .c,s,st5 [] [] (t.map some) c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .e,none,st5 [] [] [] (t.reverse.map some++c) u⟩:=by
  intro t
  induction t with
  | nil=>intro c s;exact d148 φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .c,s,st5 [] [] ((x :: t).map some) c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .c,some x,st5 [] [] (t.map some) (some x :: c) u⟩ :=
      d125 φ₁ φ₂ d s x (t.map some) c u
    rw [e,ih]
    simp
theorem d143 (hd:d=none → ∀ x,φ₁ x=none) :
    ∀ (t:List Γ₀) (u:List Γ₁) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .e,s,st5 [] [] [] (t.map some) u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨none,none,st5 [] [] [] [] ((t.filterMap φ₁).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u s;exact d147 φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .e,s,st5 [] [] [] ((x :: t).map some) u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .e,some x,st5 [] [] [] (t.map some) ((φ₁ x).toList++u)⟩ :=
      d124 φ₁ φ₂ d hd s x (t.map some) u
    rw [e,ih]
    cases hφ : φ₁ x <;> simp [hφ]
theorem tp_run [Fintype Γ₀] (hd₁:d=none → ∀ x,φ₁ x=none)
    (hd₂:d=none → ∀ x,φ₂ x=none) (l:List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1+(l.length+1)+(l.length+1) +
        (l.length+1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1 +
    (l.length+1)+(l.length+1)+(l.length+1)]
    (some c)) (d4 (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (d5 (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1+(l.length+1)+(l.length+1) +
      (l.length+1)]
    (some (⟨some .a,none,Function.update (fun _=>[]) .inp l⟩:TPCfg Γ₀ Γ₁)) =
    some (⟨none,none,Function.update (fun _=>[]) .out
      (l.filterMap φ₁++l.filterMap φ₂)⟩:TPCfg Γ₀ Γ₁)
  have hA:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .a,none,st5 l [] [] [] []⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .b,none,st5 [] (l.reverse.map some) [] [] []⟩:=by
    simpa using d146 φ₁ φ₂ d [] [] [] l [] none
  have hB:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .b,none,st5 [] (l.reverse.map some) [] [] []⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .c,none,st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩:=by
    have:=d145 φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .c,none,st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .e,none,st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩:=by
    simpa using d144 φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .e,none,st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none,none,st5 [] [] [] [] (l.filterMap φ₁++l.filterMap φ₂)⟩:=by
    have:=d143 φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    ← d106,hA,hB,hC,hE,d151]
theorem d10 {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h:∀ a,eb (f a)=(ea a).filterMap φ₁++(ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:∀ φ : αΓ → Option βΓ,d=none → ∀ x,φ x=none:=by
    intro φ hdn x
    by_cases hn:Nonempty βΓ
    · simp [d,hn] at hdn
    · cases hφ : φ x with
      | none=>rfl
      | some y=>exact absurd ⟨y⟩ hn
  exact ⟨{
    tm:=tp φ₁ φ₂ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 4 * Polynomial.X+Polynomial.C 4
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+((ea a).length+1)+((ea a).length+1) +
          ((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length+1 +
            ((ea a).length+1)+((ea a).length+1)+((ea a).length+1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
inductive FX
  | I | W | T | O
  deriving DecidableEq
instance:Fintype FX :=
  Fintype.ofList [FX.I,FX.W,FX.T,FX.O] (fun x=>by cases x <;> simp)
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq
instance:Fintype FL :=
  Fintype.ofList [FL.l1,FL.l2,FL.l3,FL.l4,FL.l5] (fun x=>by cases x <;> simp)
variable (M:FinTM2)
abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k=>M.Γ k
  | Sum.inr FX.I=>Bool ⊕ Bool
  | Sum.inr FX.W=>Bool
  | Sum.inr FX.T=>Bool
  | Sum.inr FX.O=>Bool ⊕ Bool
abbrev FstΛ : Type:=M.Λ ⊕ FL
abbrev Fstσ : Type:=M.σ × Option (Bool ⊕ Bool)
def bit:Option (Bool ⊕ Bool) → Bool
  | none=>false
  | some (Sum.inl b)=>b
  | some (Sum.inr b)=>b
def isFst:Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _)=>true
  | _=>false
variable {M}
def trF:TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s=>f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trF q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr FL.l3)
variable (M)
def d0 (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l=>trF (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o=>(s.1,o))
      (.branch (fun s=>s.2.isSome)
        (.branch (fun s=>isFst s.2)
          (.push (Sum.inr FX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l1)))
        (.goto fun _=>Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s=>e₀ (bit s.2)) (.goto fun _=>Sum.inr FL.l2))
        (.goto fun _=>Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.O) (fun s=>Sum.inr (bit s.2)) (.goto fun _=>Sum.inr FL.l3))
        (.goto fun _=>Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o=>(s.1,o.map fun y=>Sum.inl (e₁ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l4))
        (.goto fun _=>Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.O) (fun s=>Sum.inl (bit s.2)) (.goto fun _=>Sum.inr FL.l5))
        .halt)
def firstM (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool):FinTM2 :=
  haveI:=M.kFin
  haveI:=M.ΛFin
  haveI:=M.σFin
  { K:=M.K ⊕ FX
    k₀:=Sum.inr FX.I
    k₁:=Sum.inr FX.O
    Γ := FstΓ M
    Λ := FstΛ M
    main:=Sum.inr FL.l1
    σ := Fstσ M
    initialState:=(M.initialState,none)
    Γk₀Fin:=inferInstanceAs (Fintype (Bool ⊕ Bool))
    m:=d0 M e₀ e₁ }
variable {M}
def fstk (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)):∀ k,List (FstΓ M k)
  | Sum.inl k=>S k
  | Sum.inr FX.I=>i
  | Sum.inr FX.W=>w
  | Sum.inr FX.T=>t
  | Sum.inr FX.O=>o
section fstk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
  (o:List (Bool ⊕ Bool))
theorem d23 (k:M.K) (x:List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x=fstk (Function.update S k x) i w t o:=by
  funext j
  rcases j with j | j
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show x=Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j=Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];cases j <;> rfl
theorem d33 (i':List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.I) i'=fstk S i' w t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d45 (w':List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.W) w'=fstk S i w' t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d18 (t':List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.T) t'=fstk S i w t' o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d46 (o':List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.O) o'=fstk S i w t o':=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
end fstk
abbrev FCfg1 (M:FinTM2):Type:=TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)
def embF (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (c:TM2.Cfg M.Γ M.Λ M.σ):FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl),(c.var,b),fstk c.stk i w t o⟩
theorem simF (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,List (M.Γ k)) :
    TM2.stepAux (trF q) ((v,b):Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [← d23] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← d23] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem stepF (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool) (b:Option (Bool ⊕ Bool))
    (i:List (Bool ⊕ Bool)) (w t:List Bool) (o:List (Bool ⊕ Bool))
    (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:TM2.step M.m c=some c') :
    TM2.step (d0 M e₀ e₁) (embF b i w t o c)=some (embF b i w t o c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
theorem d6 {σ : Type} (f : σ → Option σ) {a b:ℕ} {x y z : σ}
    (h₁:(flip bind f)^[a] (some x)=some y) (h₂:(flip bind f)^[b] (some y)=some z) :
    (flip bind f)^[b+a] (some x)=some z:=by
  rw [Function.iterate_add_apply,h₁,h₂]
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
section fstk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
  (o:List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k:M.K):fstk S i w t o (Sum.inl k)=S k:=rfl
@[simp] theorem fstk_I:fstk S i w t o (Sum.inr FX.I)=i:=rfl
@[simp] theorem fstk_W:fstk S i w t o (Sum.inr FX.W)=w:=rfl
@[simp] theorem fstk_T:fstk S i w t o (Sum.inr FX.T)=t:=rfl
@[simp] theorem fstk_O:fstk S i w t o (Sum.inr FX.O)=o:=rfl
end fstk
variable (v:M.σ) (S:∀ k,List (M.Γ k)) (w:List Bool) (o:List (Bool ⊕ Bool))
theorem f1_inl (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inl a :: i) w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l1),(v,some (Sum.inl a)),fstk S i w (a :: t) o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33,d18,isFst,bit]
theorem f1_inr (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inr a :: i) w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l1),(v,some (Sum.inr a)),fstk S i (a :: w) t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33,d45,isFst,bit]
theorem f1_nil (b:Option (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S [] w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l2),(v,none),fstk S [] w t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33]
theorem loop1:∀ (i:List (Bool ⊕ Bool)) (w t:List Bool) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[i.length+1]
        (some (⟨some (Sum.inr FL.l1),(v,b),fstk S i w t o⟩:FCfg1 M)) =
      some ⟨some (Sum.inr FL.l2),(v,none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse++w)
          ((i.filterMap Sum.getLeft?).reverse++t) o⟩:=by
  intro i
  induction i with
  | nil=>intro w t b;exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons,Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e:flip bind (TM2.step (d0 M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inl a :: i) w t o⟩:FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1),(v,some (Sum.inl a)),fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e,ih];simp [List.filterMap_cons]
    | inr a =>
      have e:flip bind (TM2.step (d0 M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inr a :: i) w t o⟩:FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1),(v,some (Sum.inr a)),fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e,ih];simp [List.filterMap_cons]
theorem d168 (b:Option (Bool ⊕ Bool)) (a:Bool) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w (a :: t) o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l2),(v,some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d23,bit]
theorem f2_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inl M.main),(v,none),fstk S [] w [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18]
theorem loop2:∀ (t:List Bool) (S:∀ k,List (M.Γ k)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[t.length+1]
        (some (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w t o⟩:FCfg1 M)) =
      some ⟨some (Sum.inl M.main),(v,none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀++S M.k₀)) [] w [] o⟩:=by
  intro t
  induction t with
  | nil =>
    intro S b
    have:Function.update S M.k₀ (([]:List Bool).reverse.map e₀++S M.k₀)=S:=by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w (a :: t) o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l2),(v,some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩:=d168 e₀ e₁ v S w o b a t
    rw [e,ih];simp
theorem d167 (b:Option (Bool ⊕ Bool)) (a:Bool) (w:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l3),(v,b),fstk S [] (a :: w) [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l3),(v,some (Sum.inl a)),fstk S [] w [] (Sum.inr a :: o)⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d45,d46,bit]
theorem f3_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l3),(v,b),fstk S [] [] [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l4),(v,none),fstk S [] [] [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d45]
theorem loop3:∀ (w:List Bool) (o:List (Bool ⊕ Bool)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[w.length+1]
        (some (⟨some (Sum.inr FL.l3),(v,b),fstk S [] w [] o⟩:FCfg1 M)) =
      some ⟨some (Sum.inr FL.l4),(v,none),fstk S [] [] [] (w.reverse.map Sum.inr++o)⟩:=by
  intro w
  induction w with
  | nil=>intro o b;exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l3),(v,b),fstk S [] (a :: w) [] o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l3),(v,some (Sum.inl a)),fstk S [] w [] (Sum.inr a :: o)⟩ :=
      d167 e₀ e₁ v S o b a w
    rw [e,ih];simp
theorem d166 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₁) (m:List (M.Γ M.k₁)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr FL.l4),(v,some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d23,bit]
theorem f4_nil (b:Option (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ []) [] [] t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l5),(v,none),fstk (Function.update S M.k₁ []) [] [] t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d23]
theorem loop4:∀ (m:List (M.Γ M.k₁)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[m.length+1]
        (some (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr FL.l5),(v,none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr FL.l4),(v,some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩:=d166 e₀ e₁ v S o b y m t
    rw [e,ih];simp
theorem d165 (b:Option (Bool ⊕ Bool)) (a:Bool) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] (a :: t) o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l5),(v,some (Sum.inl a)),fstk S [] [] t (Sum.inl a :: o)⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d46,bit]
theorem f5_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] [] o⟩:FCfg1 M) =
      some ⟨none,(v,none),fstk S [] [] [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18]
theorem loop5:∀ (t:List Bool) (o:List (Bool ⊕ Bool)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[t.length+1]
        (some (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] t o⟩:FCfg1 M)) =
      some ⟨none,(v,none),fstk S [] [] [] (t.reverse.map Sum.inl++o)⟩:=by
  intro t
  induction t with
  | nil=>intro o b;exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] (a :: t) o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l5),(v,some (Sum.inl a)),fstk S [] [] t (Sum.inl a :: o)⟩ :=
      d165 e₀ e₁ v S o b a t
    rw [e,ih];simp
end Lib.Machines
end
section
namespace Lib.Machines
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
theorem d97:(fstk (fun _=>[]) [] [] [] []:∀ k,List (FstΓ M k))=fun _=>[]:=by
  funext j;rcases j with j | (_ | _ | _ | _) <;> rfl
theorem d96 (i:List (Bool ⊕ Bool)) :
    (fstk (fun _=>[]) i [] [] []:∀ k,List (FstΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (FstΓ M k)) (Sum.inr FX.I) i :=
  (d33 (fun _=>[]) [] [] [] [] i).symm.trans (by rw [d97])
theorem d95 (o:List (Bool ⊕ Bool)) :
    (fstk (fun _=>[]) [] [] [] o:∀ k,List (FstΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (FstΓ M k)) (Sum.inr FX.O) o :=
  (d46 (fun _=>[]) [] [] [] [] o).symm.trans (by rw [d97])
theorem d110 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (l:List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main),(M.initialState,b),
        fstk (Function.update (fun _=>[]) M.k₀ l) i w t o⟩:FCfg1 M):=by
  rw [d4];rfl
theorem d111 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (m:List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr FL.l3),(M.initialState,b),
        fstk (Function.update (fun _=>[]) M.k₁ m) i w t o⟩:FCfg1 M):=by
  rw [d5];rfl
theorem d16 {γ δ : Type} (l:List γ) :
    l.filterMap (fun _=>(none:Option δ))=[]:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp
theorem d26 (x w:List Bool) :
    (encodePair (x,w)).filterMap Sum.getLeft? = x:=by
  have h1:(Sum.getLeft? ∘ (Sum.inl:Bool → Bool ⊕ Bool):Bool → Option Bool)=some:=rfl
  have h2:(Sum.getLeft? ∘ (Sum.inr:Bool → Bool ⊕ Bool):Bool → Option Bool)=fun _=>none:=rfl
  simp only [encodePair,List.filterMap_append,List.filterMap_map,h1,h2,
    List.filterMap_some,d16,List.append_nil]
theorem d24 (x w:List Bool) :
    (encodePair (x,w)).filterMap Sum.getRight? = w:=by
  have h1:(Sum.getRight? ∘ (Sum.inl:Bool → Bool ⊕ Bool):Bool → Option Bool)=fun _=>none:=rfl
  have h2:(Sum.getRight? ∘ (Sum.inr:Bool → Bool ⊕ Bool):Bool → Option Bool)=some:=rfl
  simp only [encodePair,List.filterMap_append,List.filterMap_map,h1,h2,
    List.filterMap_some,d16,List.nil_append]
theorem d9 (x w:List Bool) :
    (encodePair (x,w)).length=x.length+w.length:=by
  simp [encodePair]
theorem d107 (x w0:List Bool) (m:List (M.Γ M.k₁)) (s:ℕ)
    (h:(flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀)))=some (haltList M m)) :
    ∃ n,n ≤ s+2 * x.length+2 * w0.length+2 * m.length+5 ∧
      (flip bind (TM2.step (d0 M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x,w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁,w0))):=by
  have q1:(flip bind (TM2.step (d0 M e₀ e₁)))^[(encodePair (x,w0)).length+1]
      (some (initList (firstM M e₀ e₁) (encodePair (x,w0)))) =
      some (⟨some (Sum.inr FL.l2),(M.initialState,none),
        fstk (fun _=>[]) [] w0.reverse x.reverse []⟩:FCfg1 M):=by
    have:=loop1 e₀ e₁ M.initialState (fun _=>[]) [] (encodePair (x,w0)) [] [] none
    rw [d26,d24,List.append_nil,List.append_nil,d96] at this
    exact (congrArg (fun c=>(flip bind (TM2.step (d0 M e₀ e₁)))^[
      (encodePair (x,w0)).length+1] (some c))
      (d4 (firstM M e₀ e₁) (encodePair (x,w0)))).trans this
  have q2:(flip bind (TM2.step (d0 M e₀ e₁)))^[x.reverse.length+1]
      (some (⟨some (Sum.inr FL.l2),(M.initialState,none),
        fstk (fun _=>[]) [] w0.reverse x.reverse []⟩:FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))):=by
    have:=loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _=>[]) none
    rw [d110]
    simpa using this
  have q3:=d59 (TM2.step M.m) (TM2.step (d0 M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [d111] at q3
  have q4:(flip bind (TM2.step (d0 M e₀ e₁)))^[w0.reverse.length+1]
      (some (⟨some (Sum.inr FL.l3),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] w0.reverse [] []⟩:FCfg1 M)) =
      some (⟨some (Sum.inr FL.l4),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩:FCfg1 M):=by
    have:=loop3 e₀ e₁ M.initialState (Function.update (fun _=>[]) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5:(flip bind (TM2.step (d0 M e₀ e₁)))^[m.length+1]
      (some (⟨some (Sum.inr FL.l4),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩:FCfg1 M)) =
      some (⟨some (Sum.inr FL.l5),(M.initialState,none),
        fstk (fun _=>[]) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩:FCfg1 M):=by
    have:=loop4 e₀ e₁ M.initialState (fun _=>[]) (w0.map Sum.inr) m [] none
    simpa using this
  have q6:(flip bind (TM2.step (d0 M e₀ e₁)))^[(m.reverse.map e₁).length+1]
      (some (⟨some (Sum.inr FL.l5),(M.initialState,none),
        fstk (fun _=>[]) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩:FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁,w0))):=by
    have:=loop5 e₀ e₁ M.initialState (fun _=>[]) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [d95] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (d5 (firstM M e₀ e₁) (encodePair (m.map e₁,w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [d9,List.length_reverse,List.length_map]
  omega
theorem d61 (f:List Bool → List Bool)
    (c:TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p:List Bool × List Bool=>(f p.1,p.2))):=by
  let e₀:Bool → c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun
  let e₁:c.tm.Γ c.tm.k₁ → Bool:=c.outputAlphabet
  let T:Polynomial ℕ :=
    c.time+Polynomial.C 2 * (Polynomial.X+Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X+Polynomial.C 5
  have key:∀ p:List Bool × List Bool,∃ n,n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (d0 c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1,p.2))):=by
    rintro ⟨x,w⟩
    have hs:∃ s,s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps,(c.outputsFun x).steps_le_m,(c.outputsFun x).evals_in_steps⟩
    obtain ⟨s,b1,h⟩:=hs
    obtain ⟨n,hn,hrun⟩:=d107 e₀ e₁ x w _ s h
    have hm:(List.map c.outputAlphabet.invFun (f x)).map e₁=f x:=by
      rw [List.map_map]
      conv_rhs=>rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _=>c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n,hn.trans ?_,hrun⟩
    have h':=h
    rw [d5,d4] at h'
    have hlen:=d67 c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self,List.length_map] at hlen
    have hin:((Function.update (fun _=>[]:∀ k,List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length:=by
      by_cases hk:c.tm.k₁=c.tm.k₀
      · rw [hk,Function.update_self,List.length_map]
      · rw [Function.update_of_ne hk];simp
    have b2:Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length+w.length) c.time :=
      d37 _ (by omega)
    have hmul:maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length+w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,d9,List.length_map]
    omega
  exact ⟨{
    tm:=firstM c.tm e₀ e₁
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=T
    outputsFun:=fun p =>
      { steps:=Classical.choose (key p)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          exact (congrArg (fun l=>(flip bind (TM2.step (d0 c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l=>some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1,p.2))).symm))
        steps_le_m:=(Classical.choose_spec (key p)).1 } }⟩
end Lib.Machines
end
section
namespace Lib.Machines.Iter
open Turing
inductive IX
  | I | C | T | O
  deriving DecidableEq
instance:Fintype IX :=
  Fintype.ofList [IX.I,IX.C,IX.T,IX.O] (fun x=>by cases x <;> simp)
inductive IL
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq
instance:Fintype IL :=
  Fintype.ofList [IL.l1,IL.l2,IL.l3,IL.l4,IL.l5,IL.l6] (fun x=>by cases x <;> simp)
variable (M:FinTM2)
abbrev ItΓ : M.K ⊕ IX → Type
  | Sum.inl k=>M.Γ k
  | Sum.inr IX.I=>Bool ⊕ Bool
  | Sum.inr IX.C=>Bool
  | Sum.inr IX.T=>Bool
  | Sum.inr IX.O=>Bool
abbrev ItΛ : Type:=M.Λ ⊕ IL
abbrev Itσ : Type:=M.σ × Option (Bool ⊕ Bool)
variable {M}
def trI:TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s=>f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trI q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr IL.l4)
variable (M)
def d1 (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l=>trI (M.m l)
  | Sum.inr IL.l1 =>
    .pop (Sum.inr IX.I) (fun s o=>(s.1,o))
      (.branch (fun s=>s.2.isSome)
        (.branch (fun s=>isFst s.2)
          (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l1))
          (.push (Sum.inr IX.C) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l1)))
        (.goto fun _=>Sum.inr IL.l2))
  | Sum.inr IL.l2 =>
    .pop (Sum.inr IX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s=>e₀ (bit s.2)) (.goto fun _=>Sum.inr IL.l2))
        (.goto fun _=>Sum.inr IL.l3))
  | Sum.inr IL.l3 =>
    .pop (Sum.inr IX.C) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.goto fun _=>Sum.inl M.main)
        (.goto fun _=>Sum.inr IL.l5))
  | Sum.inr IL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o=>(s.1,o.map fun y=>Sum.inl (e₁ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l4))
        (.goto fun _=>Sum.inr IL.l2))
  | Sum.inr IL.l5 =>
    .pop (Sum.inl M.k₀) (fun s o=>(s.1,o.map fun y=>Sum.inl (d₀ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l5))
        (.goto fun _=>Sum.inr IL.l6))
  | Sum.inr IL.l6 =>
    .pop (Sum.inr IX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.O) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l6))
        .halt)
def iterM (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool):FinTM2 :=
  haveI:=M.kFin
  haveI:=M.ΛFin
  haveI:=M.σFin
  { K:=M.K ⊕ IX
    k₀:=Sum.inr IX.I
    k₁:=Sum.inr IX.O
    Γ := ItΓ M
    Λ := ItΛ M
    main:=Sum.inr IL.l1
    σ := Itσ M
    initialState:=(M.initialState,none)
    Γk₀Fin:=inferInstanceAs (Fintype (Bool ⊕ Bool))
    m:=d1 M e₀ d₀ e₁ }
variable {M}
def istk (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    ∀ k,List (ItΓ M k)
  | Sum.inl k=>S k
  | Sum.inr IX.I=>i
  | Sum.inr IX.C=>cn
  | Sum.inr IX.T=>t
  | Sum.inr IX.O=>o
section istk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
@[simp] theorem istk_M (k:M.K):istk S i cn t o (Sum.inl k)=S k:=rfl
@[simp] theorem istk_I:istk S i cn t o (Sum.inr IX.I)=i:=rfl
@[simp] theorem istk_C:istk S i cn t o (Sum.inr IX.C)=cn:=rfl
@[simp] theorem istk_T:istk S i cn t o (Sum.inr IX.T)=t:=rfl
@[simp] theorem istk_O:istk S i cn t o (Sum.inr IX.O)=o:=rfl
theorem d15 (k:M.K) (x:List (M.Γ k)) :
    Function.update (istk S i cn t o) (Sum.inl k) x=istk (Function.update S k x) i cn t o:=by
  funext j
  rcases j with j | j
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show x=Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j=Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];cases j <;> rfl
theorem d32 (i':List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr IX.I) i'=istk S i' cn t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d44 (cn':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.C) cn'=istk S i cn' t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d14 (t':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.T) t'=istk S i cn t' o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d72 (o':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.O) o'=istk S i cn t o':=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
end istk
abbrev ICfg (M:FinTM2):Type:=TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)
def embI (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (c:TM2.Cfg M.Γ M.Λ M.σ):ICfg M :=
  ⟨some (c.l.elim (Sum.inr IL.l4) Sum.inl),(c.var,b),istk c.stk i cn t o⟩
theorem simI (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,List (M.Γ k)) :
    TM2.stepAux (trI q) ((v,b):Itσ M) (istk S i cn t o) =
      embI b i cn t o (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [← d15] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← d15] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trI,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem stepI (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
    (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:TM2.step M.m c=some c') :
    TM2.step (d1 M e₀ d₀ e₁) (embI b i cn t o c)=some (embI b i cn t o c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (simI b i cn t o (M.m l) v S)
theorem d108 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (l:List (M.Γ M.k₀)) :
    embI b i cn t o (initList M l) =
      (⟨some (Sum.inl M.main),(M.initialState,b),
        istk (Function.update (fun _=>[]) M.k₀ l) i cn t o⟩:ICfg M):=by
  rw [d4];rfl
theorem d109 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (m:List (M.Γ M.k₁)) :
    embI b i cn t o (haltList M m) =
      (⟨some (Sum.inr IL.l4),(M.initialState,b),
        istk (Function.update (fun _=>[]) M.k₁ m) i cn t o⟩:ICfg M):=by
  rw [d5];rfl
theorem d94:(istk (fun _=>[]) [] [] [] []:∀ k,List (ItΓ M k))=fun _=>[]:=by
  funext j;rcases j with j | (_ | _ | _ | _) <;> rfl
theorem d93 (i:List (Bool ⊕ Bool)) :
    (istk (fun _=>[]) i [] [] []:∀ k,List (ItΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (ItΓ M k)) (Sum.inr IX.I) i :=
  (d32 (fun _=>[]) [] [] [] [] i).symm.trans (by rw [d94])
theorem d92 (o:List Bool) :
    (istk (fun _=>[]) [] [] [] o:∀ k,List (ItΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (ItΓ M k)) (Sum.inr IX.O) o :=
  (d72 (fun _=>[]) [] [] [] [] o).symm.trans (by rw [d94])
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
variable (v:M.σ) (S:∀ k,List (M.Γ k))
theorem i1_inl (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inl a :: i) cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l1),(v,some (Sum.inl a)),istk S i cn (a :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32,d14,isFst,bit]
theorem i1_inr (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inr a :: i) cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l1),(v,some (Sum.inr a)),istk S i (a :: cn) t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32,d44,isFst,bit]
theorem i1_nil (b:Option (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S [] cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,none),istk S [] cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32]
theorem iloop1 (o:List Bool) :
    ∀ (i:List (Bool ⊕ Bool)) (cn t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[i.length+1]
        (some (⟨some (Sum.inr IL.l1),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨some (Sum.inr IL.l2),(v,none),
        istk S [] ((i.filterMap Sum.getRight?).reverse++cn)
          ((i.filterMap Sum.getLeft?).reverse++t) o⟩:=by
  intro i
  induction i with
  | nil=>intro cn t b;exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons,Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inl a :: i) cn t o⟩:ICfg M)) =
          some ⟨some (Sum.inr IL.l1),(v,some (Sum.inl a)),istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e,ih];simp [List.filterMap_cons]
    | inr a =>
      have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inr a :: i) cn t o⟩:ICfg M)) =
          some ⟨some (Sum.inr IL.l1),(v,some (Sum.inr a)),istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e,ih];simp [List.filterMap_cons]
theorem d158 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2),(v,b),istk S i cn (a :: t) o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i2_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2),(v,b),istk S i cn [] o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l3),(v,none),istk S i cn [] o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14]
theorem iloop2 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (t:List Bool) (S:∀ k,List (M.Γ k)) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[t.length+1]
        (some (⟨some (Sum.inr IL.l2),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨some (Sum.inr IL.l3),(v,none),
        istk (Function.update S M.k₀ (t.reverse.map e₀++S M.k₀)) i cn [] o⟩:=by
  intro t
  induction t with
  | nil =>
    intro S b
    have:Function.update S M.k₀ (([]:List Bool).reverse.map e₀++S M.k₀)=S:=by simp
    rw [this]
    exact i2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l2),(v,b),istk S i cn (a :: t) o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l2),(v,some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      d158 e₀ d₀ e₁ v S b a i cn t o
    rw [e,ih];simp
theorem d157 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3),(v,b),istk S i (a :: cn) t o⟩:ICfg M) =
      some ⟨some (Sum.inl M.main),(v,some (Sum.inl a)),istk S i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d44]
theorem i3_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3),(v,b),istk S i [] t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l5),(v,none),istk S i [] t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d44]
theorem d156 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₁) (m:List (M.Γ M.k₁))
    (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l4),(v,some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i4_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ []) i cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,none),istk (Function.update S M.k₁ []) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d15]
theorem iloop4 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (m:List (M.Γ M.k₁)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[m.length+1]
        (some (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l2),(v,none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l4),(v,b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l4),(v,some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      d156 e₀ d₀ e₁ v S b y m i cn t o
    rw [e,ih];simp
theorem d155 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₀) (m:List (M.Γ M.k₀))
    (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l5),(v,some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i5_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ []) i cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l6),(v,none),istk (Function.update S M.k₀ []) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d15]
theorem iloop5 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (m:List (M.Γ M.k₀)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[m.length+1]
        (some (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l6),(v,none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l5),(v,b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l5),(v,some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      d155 e₀ d₀ e₁ v S b y m i cn t o
    rw [e,ih];simp
theorem d154 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6),(v,b),istk S i cn (a :: t) o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l6),(v,some (Sum.inl a)),istk S i cn t (a :: o)⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d72,bit]
theorem i6_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6),(v,b),istk S i cn [] o⟩:ICfg M) =
      some ⟨none,(v,none),istk S i cn [] o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14]
theorem iloop6 (i:List (Bool ⊕ Bool)) (cn:List Bool) :
    ∀ (t o:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[t.length+1]
        (some (⟨some (Sum.inr IL.l6),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨none,(v,none),istk S i cn [] (t.reverse++o)⟩:=by
  intro t
  induction t with
  | nil=>intro o b;exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l6),(v,b),istk S i cn (a :: t) o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l6),(v,some (Sum.inl a)),istk S i cn t (a :: o)⟩ :=
      d154 e₀ d₀ e₁ v S b a i cn t o
    rw [e,ih];simp
theorem d28 (k:M.K) :
    Function.update (fun _=>[]:∀ k,List (M.Γ k)) k []=fun _=>[] :=
  Function.update_eq_self k (fun _=>[]:∀ k,List (M.Γ k))
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
theorem d71 (g:List Bool → List Bool) (p:Polynomial ℕ)
    (hd:∀ a,d₀ (e₀ a)=a)
    (hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (M.Γ M.k₁)),s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀)))=some (haltList M m) ∧
        m.map e₁=g z) :
    ∀ (cn z:List Bool) (L:ℕ) (b:Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length,(g^[j] z).length ≤ L) →
      ∃ n,n ≤ cn.length * (p.eval L+2 * L+3)+2 * L+3 ∧
        ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
              istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] cn [] []⟩:ICfg M)) =
          some ⟨none,(M.initialState,none),
            istk (fun _=>[]) [] [] [] (g^[cn.length] z)⟩:=by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz:((z.map e₀).reverse.map d₀).reverse=z:=by
      rw [List.map_reverse,List.reverse_reverse,List.map_map]
      conv_rhs=>rw [← List.map_id z]
      exact List.map_congr_left fun a _=>hd a
    have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l5),(M.initialState,none),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2:=iloop5 e₀ d₀ e₁ M.initialState (fun _=>[]) [] [] [] (z.map e₀) [] none
    rw [d28,List.append_nil] at q2
    have q3:=iloop6 e₀ d₀ e₁ M.initialState (fun _=>[]) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil,hz] at q3
    refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3⟩
    have hz0:z.length ≤ L:=hL 0 (Nat.zero_le _)
    simp only [List.length_reverse,List.length_map,List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s,m,hs,hm,hmg⟩:=hrun z
    rw [List.length_cons] at hL
    have hz0:z.length ≤ L:=hL 0 (Nat.zero_le _)
    have hgz:(g z).length ≤ L:=hL 1 (by omega)
    have hml:m.length=(g z).length:=by rw [← hmg,List.length_map]
    have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩:ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))):=by
      rw [d108]
      exact d157 e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2:=d59 (TM2.step M.m) (TM2.step (d1 M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [d109] at q2
    have q3:=iloop4 e₀ d₀ e₁ M.initialState (fun _=>[]) [] cn [] m [] (some (Sum.inl a))
    rw [d28,List.append_nil,List.map_reverse,hmg] at q3
    have q4:=iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _=>[]) none
    rw [List.append_nil,List.reverse_reverse] at q4
    obtain ⟨n,hn,q5⟩:=ih (g z) L none (fun j hj=>by
      have:=hL (j+1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e:g^[(a :: cn).length] z=g^[cn.length] (g z):=Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3) q4) q5⟩
    have hp:p.eval z.length ≤ p.eval L:=d37 p (by omega)
    rw [List.length_reverse,List.length_cons,Nat.succ_mul]
    generalize cn.length * (p.eval L+2 * L+3)=A at hn ⊢
    omega
theorem d80 (g:List Bool → List Bool) (p:Polynomial ℕ)
    (hd:∀ a,d₀ (e₀ a)=a)
    (hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (M.Γ M.k₁)),s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀)))=some (haltList M m) ∧
        m.map e₁=g z)
    (y u:List Bool) (L:ℕ) (hL:∀ j ≤ u.length,(g^[j] y).length ≤ L) :
    ∃ n,n ≤ u.length * (p.eval L+2 * L+3)+2 * L+2 * y.length+u.length+5 ∧
      ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y,u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)):=by
  have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y,u)))) =
      some (⟨some (Sum.inr IL.l2),(M.initialState,none),
        istk (fun _=>[]) [] u.reverse y.reverse []⟩:ICfg M):=by
    have:=iloop1 e₀ d₀ e₁ M.initialState (fun _=>[]) [] (encodePair (y,u)) [] [] none
    rw [d26,d24,List.append_nil,List.append_nil,d93] at this
    exact (congrArg (fun c=>((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1] (some c))
      (d4 (iterM M e₀ d₀ e₁) (encodePair (y,u)))).trans this
  have q2:=iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _=>[]) none
  rw [List.append_nil,List.reverse_reverse] at q2
  obtain ⟨n,hn,q3⟩:=d71 e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse];exact hL)
  rw [List.length_reverse] at hn q3
  rw [d92] at q3
  have q3':((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3),(M.initialState,none),
        istk (Function.update (fun _=>[]) M.k₀ (y.map e₀)) [] u.reverse [] []⟩:ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (d5 (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3'⟩
  rw [d9,List.length_reverse]
  omega
theorem d22 (g:List Bool → List Bool) (m:List Bool → ℕ)
    (hm:∀ y:List Bool,m (g y) ≤ m y)
    (hg:∀ y:List Bool,(g y).length ≤ y.length+m y) (y:List Bool) :
    ∀ j:ℕ,m (g^[j] y) ≤ m y∧(g^[j] y).length ≤ y.length+j * m y:=by
  intro j
  induction j with
  | zero=>simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have h1:=hm (g^[j] y)
    have h2:=hg (g^[j] y)
    obtain ⟨i1,i2⟩:=ih
    generalize j * m y=A at i2 ⊢
    exact ⟨by omega,by omega⟩
theorem d70 (A B L V y u:ℕ) (hLV:L ≤ V) (hAB:A ≤ B) :
    A+2 * L+2 * y+u+5 ≤ B+2 * V+3 * (y+u)+5:=by
  omega
theorem iter_polyTime_measure (g:List Bool → List Bool)
    (c:Turing.TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) g)
    (m:List Bool → ℕ) (a:ℕ)
    (hm:∀ y:List Bool,m (g y) ≤ m y)
    (hg:∀ y:List Bool,(g y).length ≤ y.length+m y)
    (ha:∀ y:List Bool,m y ≤ a * y.length+a) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>g^[p.2.length] p.1)):=by
  let e₀:Bool → c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun
  let d₀:c.tm.Γ c.tm.k₀ → Bool:=c.inputAlphabet
  let e₁:c.tm.Γ c.tm.k₁ → Bool:=c.outputAlphabet
  let W:Polynomial ℕ :=
    Polynomial.X+Polynomial.X * (Polynomial.C a * Polynomial.X+Polynomial.C a)
  let T:Polynomial ℕ :=
    Polynomial.X * (c.time.comp W+Polynomial.C 2 * W+Polynomial.C 3) +
      Polynomial.C 2 * W+Polynomial.C 3 * Polynomial.X+Polynomial.C 5
  have hd:∀ a,d₀ (e₀ a)=a:=fun a=>c.inputAlphabet.right_inv a
  have hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m)∧m.map e₁=g z:=by
    intro z
    refine ⟨(c.outputsFun z).steps,List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m,(c.outputsFun z).evals_in_steps,?_⟩
    rw [List.map_map]
    conv_rhs=>rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _=>c.outputAlphabet.right_inv y
  have key:∀ q:List Bool × List Bool,∃ n,n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (d1 c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)):=by
    rintro ⟨y,u⟩
    have hL:∀ j ≤ u.length,
        (g^[j] y).length ≤ y.length+u.length * (a * y.length+a):=by
      intro j hj
      have h1:=(d22 g m hm hg y j).2
      have h2:j * m y ≤ u.length * (a * y.length+a):=Nat.mul_le_mul hj (ha y)
      omega
    obtain ⟨n,hn,hr⟩:=d80 e₀ d₀ e₁ g c.time hd hrun y u
      (y.length+u.length * (a * y.length+a)) hL
    have hLV:y.length+u.length * (a * y.length+a) ≤
        (y.length+u.length)+(y.length+u.length) * (a * (y.length+u.length)+a) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
    have hp:=d37 c.time hLV
    have hmul:u.length * (Polynomial.eval (y.length+u.length * (a * y.length+a)) c.time +
          2 * (y.length+u.length * (a * y.length+a))+3) ≤
        (y.length+u.length) * (Polynomial.eval
          ((y.length+u.length)+(y.length+u.length) * (a * (y.length+u.length)+a))
            c.time +
            2 * ((y.length+u.length) +
              (y.length+u.length) * (a * (y.length+u.length)+a))+3) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n,hn.trans ?_,hr⟩
    simp only [T,W,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,d9]
    exact d70 _ _ _ _ _ _ hLV hmul
  exact ⟨{
    tm:=iterM c.tm e₀ d₀ e₁
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=T
    outputsFun:=fun q =>
      { steps:=Classical.choose (key q)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          exact (congrArg (fun l=>(flip bind (TM2.step (d1 c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l=>some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m:=(Classical.choose_spec (key q)).1 } }⟩
theorem iter_polyTime (g:List Bool → List Bool)
    (c:TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) g)
    (k:ℕ) (hk:∀ y:List Bool,(g y).length ≤ y.length+k) :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
  iter_polyTime_measure g c (fun _=>k) k (fun _=>le_rfl) hk (fun _=>Nat.le_add_left k _)
end Lib.Machines.Iter
end
section
namespace Lib.Machines
open PEqualNP.Library
theorem d2 {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a,φ (h a)=some (g a)) (l:List α):(l.map h).filterMap φ = l.map g:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [hφ,ih]
theorem d8 {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a,φ (h a)=none) (l:List α):(l.map h).filterMap φ = []:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [hφ,ih]
theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf:PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg:PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a=>g (f a)):=by
  obtain ⟨c1⟩:=hf
  obtain ⟨c2⟩:=hg
  exact d77 ea eb ec f g c1 c2
theorem d84 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(p.2,p.1)):=by
  refine d10 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun _=>none) (fun b=>some (Sum.inl b)) s)
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some (Sum.inr b)) (fun _=>none) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d8 Sum.inl _ (fun _=>rfl) x,
    d2 Sum.inr _ Sum.inl (fun _=>rfl) w,
    d2 Sum.inl _ Sum.inr (fun _=>rfl) x,
    d8 Sum.inr _ (fun _=>rfl) w]
  simp
theorem d171 :
    PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x)
      PEqualNP.Library.encodePair (fun x:List Bool=>(x,x)):=by
  refine d10 _ _ _
    (fun b:Bool=>some (Sum.inl b)) (fun b:Bool=>some (Sum.inr b)) ?_
  intro x
  have h1:=d2 (fun b:Bool=>b) (fun b:Bool=>some (Sum.inl (β := Bool) b))
    Sum.inl (fun _=>rfl) x
  have h2:=d2 (fun b:Bool=>b) (fun b:Bool=>some (Sum.inr (α := Bool) b))
    Sum.inr (fun _=>rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair,h1,h2]
theorem d170 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.1):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some b) (fun _=>none) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d2 Sum.inl _ (fun b=>b) (fun _=>rfl) x,
    d8 Sum.inr _ (fun _=>rfl) w]
  simp
theorem d169 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.2):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun _=>none) (fun b=>some b) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d8 Sum.inl _ (fun _=>rfl) x,
    d2 Sum.inr _ (fun b=>b) (fun _=>rfl) w]
  simp
theorem d74 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.1++p.2):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some b) (fun b=>some b) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d2 Sum.inl _ (fun b=>b) (fun _=>rfl) x,
    d2 Sum.inr _ (fun b=>b) (fun _=>rfl) w]
  simp
theorem d38 {f:List Bool → List Bool}
    (hf:Lib.CPTs f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(f p.1,p.2)):=by
  obtain ⟨c⟩:=hf
  exact d61 f c
theorem d101 {g:List Bool → List Bool}
    (hg:Lib.CPTs g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(p.1,g p.2)) :=
  cpt_comp (cpt_comp d84 (d38 hg)) d84
theorem cpt_pair {f g:List Bool → List Bool}
    (hf:Lib.CPTs f)
    (hg:Lib.CPTs g) :
    PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x)
      PEqualNP.Library.encodePair (fun x:List Bool=>(f x,g x)) :=
  cpt_comp (cpt_comp d171 (d101 hg)) (d38 hf)
theorem cpt_id :
    Lib.CPTs (fun x:List Bool=>x):=by
  refine d7 _ _ _ (fun b:Bool=>some b) ?_
  intro x
  have h:=d2 (fun b:Bool=>b) (fun b:Bool=>some b) (fun b=>b)
    (fun _=>rfl) x
  simp only [List.map_id'] at h
  exact h.symm
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
def fstRun {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin:Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q,[]=>(fin q).toList
  | q,a :: l=>(δ q a).2.toList++fstRun δ fin (δ q a).1 l
def fstRun2 {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q,[]=>(fin q).toList
  | q,a :: l=>(δ q a).2.1.toList++(δ q a).2.2.toList++fstRun2 δ fin (δ q a).1 l
theorem d36 {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin:Q → Option Γ₁)
    (q:Q) (l:List Γ₀) :
    fstRun δ fin q l=fstRun2 (fun q a=>((δ q a).1,(δ q a).2,none)) fin q l:=by
  induction l generalizing q with
  | nil=>rfl
  | cons a l ih=>simp [fstRun,fstRun2,ih]
inductive TrK:Type
  | inp | tmp | out
  deriving DecidableEq
instance:Fintype TrK :=
  Fintype.ofList [.inp,.tmp,.out] (fun x=>by cases x <;> simp)
variable {Γ₀ Γ₁ Q:Type}
abbrev TrΓ (Γ₀ Γ₁ Q:Type):TrK → Type
  | .inp => Γ₀
  | .tmp=>Q × Option Γ₀
  | .out => Γ₁
abbrev TrS (Γ₀ Q:Type):Type:=Q × Option Γ₀ × Bool
def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q,some a)=>(δ q a).2.1
  | (q,none)=>fin q
def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁):Q × Option Γ₀ → Option Γ₁
  | (q,some a)=>(δ q a).2.2
  | (_,none)=>none
def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁)
    (e:Q × Option Γ₀):List Γ₁ :=
  (trO1 δ fin e).toList++(trO2 δ e).toList
def d21 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁):Q → List Γ₀ → List (Q × Option Γ₀)
  | q,[]=>[(q,none)]
  | q,a :: l=>(q,some a) :: d21 δ (δ q a).1 l
theorem d57 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q:Q) (l:List Γ₀) :
    (d21 δ q l).length=l.length+1:=by
  induction l generalizing q with
  | nil=>rfl
  | cons a l ih=>simp [d21,ih]
theorem d85 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q:Q)
    (l:List Γ₀):(d21 δ q l).flatMap (trOut δ fin)=fstRun2 δ fin q l:=by
  induction l generalizing q with
  | nil=>simp [d21,trOut,trO1,trO2,fstRun2]
  | cons a l ih=>simp [d21,trOut,trO1,trO2,fstRun2,ih]
def d65 (o:TrS Γ₀ Q → Option Γ₁) (d:Option Γ₁)
    (next:TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s=>(o s).isSome)
    (match d with
      | some dd => .push .out (fun s=>(o s).getD dd) next
      | none=>next)
    next
def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q₀:Q)
    (d:Option Γ₁):Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop .inp (fun s o=>(s.1,o,o.isSome))
      (.branch (fun s=>s.2.2)
        (.push .tmp (fun s=>(s.1,s.2.1))
          (.load (fun s=>(match s.2.1 with
              | some a=>(δ s.1 a).1
              | none=>s.1,none,false))
            (.goto fun _=>false)))
        (.push .tmp (fun s=>(s.1,none))
          (.load (fun _=>(q₀,none,false)) (.goto fun _=>true))))
  | true =>
    .pop .tmp (fun _ o=>match o with
        | some e=>(e.1,e.2,true)
        | none=>(q₀,none,false))
      (.branch (fun s=>s.2.2)
        (d65 (fun s=>trO2 δ (s.1,s.2.1)) d
          (d65 (fun s=>trO1 δ fin (s.1,s.2.1)) d (.goto fun _=>true)))
        .halt)
def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin:Q → Option Γ₁) (q₀:Q) (d:Option Γ₁):FinTM2 where
  K:=TrK
  k₀ := .inp
  k₁ := .out
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main:=false
  σ := TrS Γ₀ Q
  initialState:=(q₀,none,false)
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=trProg δ fin q₀ d
def trSt (l:List Γ₀) (t:List (Q × Option Γ₀)) (u:List Γ₁):∀ k,List (TrΓ Γ₀ Γ₁ Q k)
  | .inp=>l
  | .tmp=>t
  | .out=>u
theorem d40 (l l':List Γ₀) (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    Function.update (trSt l t u) .inp l'=trSt l' t u:=by
  funext k;cases k <;> simp [trSt]
theorem d19 (l:List Γ₀) (t t':List (Q × Option Γ₀)) (u:List Γ₁) :
    Function.update (trSt l t u) .tmp t'=trSt l t' u:=by
  funext k;cases k <;> simp [trSt]
theorem d78 (l:List Γ₀) (t:List (Q × Option Γ₀)) (u u':List Γ₁) :
    Function.update (trSt l t u) .out u'=trSt l t u':=by
  funext k;cases k <;> simp [trSt]
theorem d87 (l:List Γ₀) :
    (trSt l [] []:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _=>[]:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .inp l:=by
  funext k;cases k <;> simp [trSt]
theorem d121 (u:List Γ₁) :
    (trSt [] [] u:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _=>[]:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .out u:=by
  funext k;cases k <;> simp [trSt]
abbrev TrCfg (Γ₀ Γ₁ Q:Type):Type:=TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
theorem d25 (o:TrS Γ₀ Q → Option Γ₁) (d:Option Γ₁) (hd:∀ _ : Γ₁,d≠none)
    (next:TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s:TrS Γ₀ Q) (l:List Γ₀)
    (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.stepAux (d65 o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList++u)):=by
  cases ho:o s with
  | none=>cases d <;> simp [d65,TM2.stepAux,ho]
  | some y =>
    cases d with
    | none=>exact absurd rfl (hd y)
    | some dd=>simp [d65,TM2.stepAux,ho,trSt,d78]
variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q₀:Q)
  (d:Option Γ₁)
theorem d123 (s:TrS Γ₀ Q) (a : Γ₀) (l:List Γ₀) (t:List (Q × Option Γ₀))
    (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false,s,trSt (a :: l) t u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false,((δ s.1 a).1,none,false),trSt l ((s.1,some a) :: t) u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d40,d19]
theorem d142 (s:TrS Γ₀ Q) (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false,s,trSt [] t u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true,(q₀,none,false),trSt [] ((s.1,none) :: t) u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d40,d19]
theorem d122 (hd:∀ _ : Γ₁,d≠none) (s:TrS Γ₀ Q) (e:Q × Option Γ₀)
    (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true,s,trSt [] (e :: t) u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true,(e.1,e.2,true),trSt [] t (trOut δ fin e++u)⟩:=by
  simp only [TM2.step,trProg,TM2.stepAux]
  have e1:(trSt [] (e :: t) u:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .tmp=e :: t:=rfl
  rw [e1]
  simp only [List.head?_cons,List.tail_cons,Bool.cond_true]
  rw [d19,d25 _ _ hd,d25 _ _ hd]
  simp [TM2.stepAux,trOut]
theorem d141 (s:TrS Γ₀ Q) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true,s,trSt [] [] u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨none,(q₀,none,false),trSt [] [] u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d19]
theorem d140 (u:List Γ₁) :
    ∀ (l:List Γ₀) (t:List (Q × Option Γ₀)) (s:TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1]
          (some (⟨some false,s,trSt l t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true,(q₀,none,false),trSt [] ((d21 δ s.1 l).reverse++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t s;exact d142 δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false,s,trSt (a :: l) t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false,((δ s.1 a).1,none,false),trSt l ((s.1,some a) :: t) u⟩ :=
      d123 δ fin q₀ d s a l t u
    rw [e,ih]
    simp [d21]
theorem d139 (hd:∀ _ : Γ₁,d≠none) :
    ∀ (t:List (Q × Option Γ₀)) (u:List Γ₁) (s:TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length+1]
          (some (⟨some true,s,trSt [] t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none,(q₀,none,false),trSt [] [] (t.reverse.flatMap (trOut δ fin)++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u s;exact d141 δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e':flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true,s,trSt [] (e :: t) u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true,(e.1,e.2,true),trSt [] t (trOut δ fin e++u)⟩ :=
      d122 δ fin q₀ d hd s e t u
    rw [e',ih]
    simp [List.flatMap_append]
theorem d138 [Fintype Γ₀] [Fintype Q] (hd:∀ _ : Γ₁,d≠none) (l:List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1+(l.length+1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1 +
    (l.length+1)] (some c)) (d4 (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (d5 (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1+(l.length+1)]
    (some (⟨some false,(q₀,none,false),Function.update (fun _=>[]) .inp l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none,(q₀,none,false),Function.update (fun _=>[]) .out (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA:(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1]
      (some (⟨some false,(q₀,none,false),trSt l [] []⟩:TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true,(q₀,none,false),trSt [] (d21 δ q₀ l).reverse []⟩:=by
    have:=d140 δ fin q₀ d [] l [] (q₀,none,false)
    rw [List.append_nil] at this
    exact this
  have hB:(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1]
      (some (⟨some true,(q₀,none,false),trSt [] (d21 δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none,(q₀,none,false),trSt [] [] (fstRun2 δ fin q₀ l)⟩:=by
    have:=d139 δ fin q₀ d hd (d21 δ q₀ l).reverse [] (q₀,none,false)
    rw [List.length_reverse,d57,List.reverse_reverse,d85,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply,← d87,hA,hB,d121]
theorem fst2_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin:Q → Option βΓ) (q₀:Q) (h:∀ a,eb (f a)=fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:∀ _ : βΓ,d≠none:=by
    intro y
    have hn:Nonempty βΓ := ⟨y⟩
    simp [d,hn]
  exact ⟨{
    tm:=trM δ fin q₀ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 2 * Polynomial.X+Polynomial.C 3
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+1+((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=d138 δ fin q₀ d hd (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1+1+((ea a).length+1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
theorem fst_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin:Q → Option βΓ) (q₀:Q)
    (h:∀ a,eb (f a)=fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a=>((δ q a).1,(δ q a).2,none)) fin q₀
    (fun a=>(h a).trans (d36 δ fin q₀ (ea a)))
end Lib.Machines
end
section
namespace Lib.Machines.Rev
open Turing PEqualNP.Library Lib.Machines
def prog:Unit → TM2.Stmt (fun _:Bool=>Bool) Unit (Option Bool)
  | () =>
    .pop false (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push true (fun s=>s.getD false) (.load (fun _=>none) (.goto fun _=>())))
        .halt)
def tm:FinTM2 where
  K:=Bool
  k₀:=false
  k₁:=true
  Γ _:=Bool
  Λ := Unit
  main:=()
  σ := Option Bool
  initialState:=none
  m:=prog
abbrev RCfg:Type:=TM2.Cfg (fun _:Bool=>Bool) Unit (Option Bool)
def st (l u:List Bool):Bool → List Bool:=fun k=>cond k u l
theorem d79 (l:List Bool) :
    st l []=Function.update (fun _=>([]:List Bool)) false l:=by
  funext k;cases k <;> simp [st]
theorem st_end (u:List Bool) :
    st [] u=Function.update (fun _=>([]:List Bool)) true u:=by
  funext k;cases k <;> simp [st]
theorem d103 (x:Bool) (l u:List Bool) :
    TM2.step prog (⟨some (),none,st (x :: l) u⟩:RCfg) =
      some ⟨some (),none,st l (x :: u)⟩:=by
  simp only [TM2.step,prog,TM2.stepAux]
  simp only [st,Bool.cond_false,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.getD_some,Option.some.injEq,TM2.Cfg.mk.injEq,true_and]
  funext k;cases k <;> simp [st]
theorem d129 (u:List Bool) :
    TM2.step prog (⟨some (),none,st [] u⟩:RCfg)=some ⟨none,none,st [] u⟩:=by
  simp only [TM2.step,prog,TM2.stepAux]
  simp only [st,Bool.cond_false,List.head?_nil,List.tail_nil,Option.isSome_none,
    Option.some.injEq,TM2.Cfg.mk.injEq,true_and]
  funext k;cases k <;> simp [st]
theorem loop:∀ (l u:List Bool),
    (flip bind (TM2.step prog))^[l.length+1] (some (⟨some (),none,st l u⟩:RCfg)) =
      some ⟨none,none,st [] (l.reverse++u)⟩:=by
  intro l
  induction l with
  | nil=>intro u;exact d129 u
  | cons x l ih =>
    intro u
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step prog) (some (⟨some (),none,st (x :: l) u⟩:RCfg)) =
        some ⟨some (),none,st l (x :: u)⟩:=d103 x l u
    rw [e,ih]
    simp
theorem run (l:List Bool) :
    (flip bind (TM2.step prog))^[l.length+1] (some (initList tm l)) =
      some (haltList tm l.reverse):=by
  refine (congrArg (fun c=>(flip bind (TM2.step prog))^[l.length+1] (some c))
    (d4 tm l)).trans (Eq.trans ?_ (congrArg some (d5 tm l.reverse)).symm)
  show (flip bind (TM2.step prog))^[l.length+1]
    (some (⟨some (),none,Function.update (fun _=>[]) false l⟩:RCfg)) =
    some (⟨none,none,Function.update (fun _=>[]) true l.reverse⟩:RCfg)
  rw [← d79,loop,← st_end]
  simp
end Lib.Machines.Rev
end
section
namespace Lib.Universal
def un (n:ℕ):List Bool:=List.replicate n true
def pairB (a b:List Bool):List Bool:=un a.length++false :: (a++b)
def unpairB (s:List Bool):List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b:List Bool):unpairB (pairB a b)=(a,b):=by
  have h1:(pairB a b).takeWhile id=un a.length:=by
    simp [pairB,un]
  have h2:(pairB a b).dropWhile id=false :: (a++b):=by
    simp [pairB,un]
  simp [unpairB,h1,h2,un]
end Lib.Universal
end
section
namespace Lib.Universal
@[simp] theorem un_zero:un 0=[]:=rfl
@[simp] theorem un_length (n:ℕ):(un n).length=n:=List.length_replicate
theorem un_succ (n:ℕ):un (n+1)=true :: un n:=rfl
def hd (s:List Bool):List Bool:=s.takeWhile id
def dropN (s:List Bool):List Bool:=(s.dropWhile id).tail
def sel (f a b:List Bool):List Bool:=if f=[] then a else b
def mulU (u v:List Bool):List Bool:=un (u.length * v.length)
def blank (s:List Bool):List Bool:=s.map fun _=>false
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
theorem d39 {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h:ComputableInPolyTime ea eb f) (e:∀ a,f a=f' a) :
    ComputableInPolyTime ea eb f':=by
  obtain rfl:f=f':=funext e
  exact h
theorem d119 {A B C:Type} (φl:A → Option C) (φr:B → Option C) (x:List A)
    (w:List B) :
    (x.map Sum.inl++w.map Sum.inr).filterMap (Sum.elim φl φr) =
      x.filterMap φl++w.filterMap φr:=by
  have h1:∀ x:List A,(x.map Sum.inl).filterMap (Sum.elim φl φr)=x.filterMap φl:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>simp [List.filterMap_cons,ih]
  have h2:∀ w:List B,(w.map Sum.inr).filterMap (Sum.elim φl φr)=w.filterMap φr:=by
    intro w;induction w with
    | nil=>rfl
    | cons a l ih=>simp [List.filterMap_cons,ih]
  rw [List.filterMap_append,h1,h2]
theorem d100 {A C:Type} (g:A → C) (l:List A) :
    l.filterMap (fun a=>some (g a))=l.map g:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [ih]
theorem d160 {A C:Type} (l:List A) :
    l.filterMap (fun _:A=>(none:Option C))=[]:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp
theorem d117 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>pairB p.1 p.2):=by
  have hA:ComputableInPolyTime encodePair encodePair
      (fun p:List Bool × List Bool=>(p.1,p.1++p.2)):=by
    refine d10 _ _ _
      (Sum.elim (fun b:Bool=>some (Sum.inl b)) (fun _:Bool=>none))
      (Sum.elim (fun b:Bool=>some (Sum.inr b)) (fun b:Bool=>some (Sum.inr b))) ?_
    rintro ⟨x,w⟩
    simp only [encodePair]
    rw [d119,d119,d100,d100,d100,d160]
    simp
  have hU:Lib.CPTs
      (fun a:List Bool=>a.map (fun _=>true)++[false]):=by
    refine fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some true))
      (fun _=>some false) () ?_
    intro a
    induction a with
    | nil=>rfl
    | cons b l ih =>
      simp only [fstRun,List.map_cons,List.cons_append,Option.toList_some] at ih ⊢
      rw [← ih];rfl
  refine d39 (cpt_comp (cpt_comp hA (d38 hU)) d74) ?_
  rintro ⟨x,w⟩
  simp [pairB,un]
theorem d35 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>if p.1=[] then p.2 else []):=by
  obtain ⟨c⟩:=d11 []
  have hI:=Iter.iter_polyTime (fun _:List Bool=>([]:List Bool)) c 0 (by simp)
  refine d39 (cpt_comp d84 hI) ?_
  rintro ⟨x,w⟩
  cases x with
  | nil=>simp
  | cons b l=>simp [Function.iterate_succ_apply']
theorem d62 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>if p.1=[] then [] else p.2):=by
  have hneg:Lib.CPTs
      (fun x:List Bool=>if x=[] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (d11 [true])) d35
  refine d39 (cpt_comp (d38 hneg) d35) ?_
  rintro ⟨x,w⟩
  cases x with
  | nil=>simp
  | cons b l=>simp
def encT (u:List Bool):List Bool:=u.flatMap (fun b=>[true,b])
def encF (v:List Bool):List Bool:=v.flatMap (fun b=>[false,b])
def twD:Bool → Bool → Bool × Option Bool
  | true,true=>(true,some true)
  | _,_=>(false,none)
theorem d137 (l:List Bool) :
    fstRun twD (fun _=>none) false l=[] ∧
      fstRun twD (fun _=>none) true l=l.takeWhile id:=by
  induction l with
  | nil=>exact ⟨rfl,rfl⟩
  | cons b l ih=>cases b <;> simp [fstRun,twD,ih.1,ih.2]
def e0D:Bool → Bool → Bool × Option Bool × Option Bool
  | false,true=>(false,none,none)
  | false,false=>(true,none,none)
  | true,b=>(true,some false,some b)
theorem d83 (l:List Bool) :
    fstRun2 e0D (fun _=>none) true l=encF l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun2,e0D,encF,ih]
theorem d73 (l:List Bool) :
    fstRun2 e0D (fun _=>none) false l=encF (l.dropWhile id).tail:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases b <;> simp [fstRun2,e0D,ih,d83]
def mkD:Bool × Bool → Bool → (Bool × Bool) × Option Bool
  | (d,false),t=>((d || !t,true),some (t || !d))
  | (d,true),b=>((d,false),some b)
def mk (l:List Bool):List Bool:=fstRun mkD (fun _=>none) (false,false) l
theorem d91 (q:Bool × Bool) (l:List Bool) :
    (fstRun mkD (fun _=>none) q l).length=l.length:=by
  induction l generalizing q with
  | nil=>rfl
  | cons b l ih=>obtain ⟨d,ph⟩:=q;cases ph <;> simp [fstRun,mkD,ih]
theorem d130 (v:List Bool) :
    fstRun mkD (fun _=>none) (true,false) (encF v)=encF v:=by
  induction v with
  | nil=>rfl
  | cons b v ih=>simp [fstRun,mkD,encF] at ih ⊢;exact ih
theorem d69 (u r:List Bool) :
    fstRun mkD (fun _=>none) (false,false) (encT u++r) =
      encT u++fstRun mkD (fun _=>none) (false,false) r:=by
  induction u with
  | nil=>rfl
  | cons b u ih=>simp [fstRun,mkD,encT] at ih ⊢;exact ih
theorem mk_nil (u:List Bool):mk (encT u++encF [])=encT u++encF []:=by
  unfold mk;rw [d69];rfl
theorem d153 (u:List Bool) (b:Bool) (v:List Bool) :
    mk (encT u++encF (b :: v))=encT (u++[b])++encF v:=by
  unfold mk
  rw [d69]
  have h:fstRun mkD (fun _=>none) (false,false) (encF (b :: v)) =
      true :: b :: encF v:=by
    have h':=d130 v
    simp [fstRun,mkD,encF] at h' ⊢
    exact h'
  rw [h]
  simp [encT]
theorem d152 (k:ℕ):∀ u t:List Bool,
    mk^[k] (encT u++encF t)=encT (u++t.take k)++encF (t.drop k):=by
  induction k with
  | zero=>intro u t;simp
  | succ k ih =>
    intro u t
    rw [Function.iterate_succ_apply]
    cases t with
    | nil=>rw [mk_nil,ih];simp
    | cons b t=>rw [d153,ih];simp
def dcD:Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | none,t=>(some t,none)
  | some t,b=>(none,some (if t then Sum.inl b else Sum.inr b))
theorem dcD_F (v:List Bool) :
    fstRun dcD (fun _=>none) none (encF v)=v.map Sum.inr:=by
  induction v with
  | nil=>rfl
  | cons b v ih=>simp [fstRun,dcD,encF] at ih ⊢;exact ih
theorem dcD_T (u r:List Bool) :
    fstRun dcD (fun _=>none) none (encT u++r) =
      u.map Sum.inl++fstRun dcD (fun _=>none) none r:=by
  induction u with
  | nil=>rfl
  | cons b u ih=>simp [fstRun,dcD,encT] at ih ⊢;exact ih
def rawDec (l:List (Bool ⊕ Bool)):List Bool × List Bool :=
  (l.filterMap Sum.getLeft?,l.filterMap Sum.getRight?)
theorem d68 (u v:List Bool) :
    rawDec (u.map Sum.inl++v.map Sum.inr)=(u,v):=by
  have h1:∀ x:List Bool,(x.map (Sum.inl (β := Bool))).filterMap Sum.getLeft? = x:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact congrArg (a :: ·) ih
  have h2:∀ x:List Bool,(x.map (Sum.inr (α := Bool))).filterMap Sum.getLeft? = []:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact ih
  have h3:∀ x:List Bool,(x.map (Sum.inl (β := Bool))).filterMap Sum.getRight? = []:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact ih
  have h4:∀ x:List Bool,(x.map (Sum.inr (α := Bool))).filterMap Sum.getRight? = x:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact congrArg (a :: ·) ih
  simp only [rawDec,List.filterMap_append,h1,h2,h3,h4,List.append_nil,List.nil_append]
theorem d34 :
    ComputableInPolyTime (fun x:List Bool=>x) encodePair unpairB:=by
  have hTw:Lib.CPTs
      (fun s:List Bool=>s.takeWhile id) :=
    fst_polyTime _ _ _ twD (fun _=>none) true (fun s=>(d137 s).2.symm)
  have hE0:Lib.CPTs
      (fun s:List Bool=>encF (s.dropWhile id).tail) :=
    fst2_polyTime _ _ _ e0D (fun _=>none) false (fun s=>(d73 s).symm)
  have hMk:Lib.CPTs mk :=
    fst_polyTime _ _ _ mkD (fun _=>none) (false,false) (fun _=>rfl)
  obtain ⟨cMk⟩:=hMk
  have hIt:=Iter.iter_polyTime mk cMk 0 (fun y=>by simp [mk,d91])
  have hDc:ComputableInPolyTime (fun x:List Bool=>x) (fun l:List (Bool ⊕ Bool)=>l)
      (fun l:List Bool=>fstRun dcD (fun _=>none) none l) :=
    fst_polyTime _ _ _ dcD (fun _=>none) none (fun _=>rfl)
  have hRaw:ComputableInPolyTime (fun l:List (Bool ⊕ Bool)=>l) encodePair rawDec:=by
    refine d10 _ _ _
      (fun s:Bool ⊕ Bool=>(Sum.getLeft? s).map Sum.inl)
      (fun s:Bool ⊕ Bool=>(Sum.getRight? s).map Sum.inr) ?_
    intro l
    simp only [rawDec,encodePair,List.map_filterMap]
  refine d39 (cpt_comp (cpt_comp (cpt_comp (cpt_pair hE0 hTw) hIt) hDc) hRaw) ?_
  intro s
  have h:=d152 (s.takeWhile id).length [] (s.dropWhile id).tail
  have e:encT []++encF (s.dropWhile id).tail=encF (s.dropWhile id).tail:=rfl
  rw [e] at h
  simp only [h,List.nil_append]
  rw [dcD_T,dcD_F,d68]
  rfl
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h:ComputableInPolyTime ea eb f) (e:∀ a,f a=f' a) :
    ComputableInPolyTime ea eb f':=by
  obtain rfl:f=f':=funext e
  exact h
def hdD:Bool → Bool → Bool × Option Bool
  | true,true=>(true,some true)
  | _,_=>(false,none)
theorem d159 (l:List Bool) :
    fstRun hdD (fun _=>none) false l=[] ∧
      fstRun hdD (fun _=>none) true l=l.takeWhile id:=by
  induction l with
  | nil=>exact ⟨rfl,rfl⟩
  | cons b l ih=>cases b <;> simp [fstRun,hdD,ih.1,ih.2]
theorem cpt_hd :
    Lib.CPTs hd :=
  fst_polyTime _ _ _ hdD (fun _=>none) true (fun s=>(d159 s).2.symm)
def dnD:Bool → Bool → Bool × Option Bool
  | false,true=>(false,none)
  | false,false=>(true,none)
  | true,b=>(true,some b)
theorem d135 (l:List Bool):fstRun dnD (fun _=>none) true l=l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun,dnD,ih]
theorem d116 (l:List Bool) :
    fstRun dnD (fun _=>none) false l=(l.dropWhile id).tail:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases b <;> simp [fstRun,dnD,ih,d135]
theorem cpt_dropN :
    Lib.CPTs dropN :=
  fst_polyTime _ _ _ dnD (fun _=>none) false (fun s=>(d116 s).symm)
theorem d118 (l:List Bool) :
    fstRun (fun (_:Unit) (_:Bool)=>((),some false)) (fun _=>none) () l=blank l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun,blank] at ih ⊢;exact ih
theorem cpt_blank :
    Lib.CPTs blank :=
  fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some false)) (fun _=>none) ()
    (fun s=>(d118 s).symm)
theorem cpt_const (l:List Bool) :
    Lib.CPTs
      (fun _:List Bool=>l) :=
  d11 l
theorem cpt_unpairB1 :
    Lib.CPTs
      (fun s:List Bool=>(unpairB s).1) :=
  cptc (cpt_comp d34 d170) (fun _=>rfl)
theorem cpt_unpairB2 :
    Lib.CPTs
      (fun s:List Bool=>(unpairB s).2) :=
  cptc (cpt_comp d34 d169) (fun _=>rfl)
theorem cpt_app2 {u v:List Bool → List Bool}
    (hu:Lib.CPTs u)
    (hv:Lib.CPTs v) :
    Lib.CPTs
      (fun s=>u s++v s) :=
  cptc (cpt_comp (cpt_pair hu hv) d74) (fun _=>rfl)
theorem cpt_pairB2 {u v:List Bool → List Bool}
    (hu:Lib.CPTs u)
    (hv:Lib.CPTs v) :
    Lib.CPTs
      (fun s=>pairB (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) d117) (fun _=>rfl)
theorem cpt_sel {f a b:List Bool → List Bool}
    (hf:Lib.CPTs f)
    (ha:Lib.CPTs a)
    (hb:Lib.CPTs b) :
    Lib.CPTs
      (fun s=>sel (f s) (a s) (b s)):=by
  have h1:=cpt_comp (cpt_pair hf ha) d35
  have h2:=cpt_comp (cpt_pair hf hb) d62
  refine cptc (cpt_app2 h1 h2) ?_
  intro s
  by_cases h:f s=[] <;> simp [sel,h]
end Lib.Universal
end
open Classical
open PEqualNP.Library Lib.Machines Lib.Universal Lib.Machines.Rev
abbrev CPTs (f:List Bool → List Bool):Prop :=
  ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f
def q22 {K:Type} {Γ : K → Type} {Λ σ : Type}:Turing.TM2.Stmt Γ Λ σ → Set (Σ k,Γ k)
  | .push k g q=>Set.range (fun v=>(⟨k,g v⟩ : Σ k,Γ k)) ∪ q22 q
  | .peek _ _ q=>q22 q
  | .pop _ _ q=>q22 q
  | .load _ q=>q22 q
  | .branch _ q₁ q₂=>q22 q₁ ∪ q22 q₂
  | .goto _ => ∅
  | .halt => ∅
lemma q110 {K:Type} {Γ : K → Type} {Λ σ : Type} [Finite σ]
    (q:Turing.TM2.Stmt Γ Λ σ):(q22 q).Finite:=by
  induction q with
  | push _ _ _ ih=>exact (Set.finite_range _).union ih
  | peek _ _ _ ih=>exact ih
  | pop _ _ _ ih=>exact ih
  | load _ _ ih=>exact ih
  | branch _ _ _ ih₁ ih₂=>exact ih₁.union ih₂
  | goto _=>exact Set.finite_empty
  | halt=>exact Set.finite_empty
def q29 {K:Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (T:∀ k,Set (Γ k)) :
    ∀ (q:Turing.TM2.Stmt Γ Λ σ),(∀ k s,(⟨k,s⟩ : Σ j,Γ j) ∈ q22 q → s ∈ T k) →
    Turing.TM2.Stmt (fun k=>{s : Γ k // s ∈ T k}) Λ σ
  | .push k g q,h => .push k (fun v=>⟨g v,h k (g v) (Or.inl ⟨v,rfl⟩)⟩)
      (q29 T q (fun j s hs=>h j s (Or.inr hs)))
  | .peek k f q,h => .peek k (fun v o=>f v (o.map Subtype.val)) (q29 T q h)
  | .pop k f q,h => .pop k (fun v o=>f v (o.map Subtype.val)) (q29 T q h)
  | .load a q,h => .load a (q29 T q h)
  | .branch f q₁ q₂,h => .branch f
      (q29 T q₁ (fun j s hs=>h j s (Or.inl hs)))
      (q29 T q₂ (fun j s hs=>h j s (Or.inr hs)))
  | .goto f,_ => .goto f
  | .halt,_ => .halt
def q67 {K:Type} {Γ : K → Type} {Λ σ : Type} (T:∀ k,Set (Γ k))
    (cfg:Turing.TM2.Cfg (fun k=>{s : Γ k // s ∈ T k}) Λ σ):Turing.TM2.Cfg Γ Λ σ :=
  ⟨cfg.l,cfg.var,fun k=>(cfg.stk k).map Subtype.val⟩
lemma q181 {K:Type} {Γ : K → Type} {Λ σ : Type} (T:∀ k,Set (Γ k)) :
    Function.Injective (q67 (Λ := Λ) (σ := σ) T):=by
  rintro ⟨l₁,v₁,S₁⟩ ⟨l₂,v₂,S₂⟩ h
  simp only [q67,Turing.TM2.Cfg.mk.injEq] at h
  obtain ⟨rfl,rfl,hS⟩:=h
  congr 1
  funext k
  exact List.map_injective_iff.mpr Subtype.val_injective (congrFun hS k)
lemma q84 {K:Type} [DecidableEq K] {Γ : K → Type} (T:∀ k,Set (Γ k))
    (S:∀ k,List {s : Γ k // s ∈ T k}) (k:K) (l:List {s : Γ k // s ∈ T k}) :
    (fun j=>(Function.update S k l j).map Subtype.val) =
      Function.update (fun j=>(S j).map Subtype.val) k (l.map Subtype.val):=by
  funext j
  by_cases h:j=k
  · subst h;simp
  · simp [h]
lemma q125 {K:Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (T:∀ k,Set (Γ k)) (q:Turing.TM2.Stmt Γ Λ σ)
    (hq:∀ k s,(⟨k,s⟩ : Σ j,Γ j) ∈ q22 q → s ∈ T k)
    (v : σ) (S:∀ k,List {s : Γ k // s ∈ T k}) :
    q67 T (Turing.TM2.stepAux (q29 T q hq) v S) =
      Turing.TM2.stepAux q v (fun k=>(S k).map Subtype.val):=by
  induction q generalizing v S with
  | push k g q ih =>
    simp only [q29,Turing.TM2.stepAux]
    rw [ih,q84];rfl
  | peek k f q ih =>
    simp only [q29,Turing.TM2.stepAux]
    exact (ih hq _ _).trans (by rw [List.head?_map])
  | pop k f q ih =>
    simp only [q29,Turing.TM2.stepAux]
    exact (ih hq _ _).trans (by rw [q84,List.head?_map,List.map_tail])
  | load a q ih =>
    simp only [q29,Turing.TM2.stepAux]
    exact ih hq (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [q29,Turing.TM2.stepAux]
    cases f v
    · exact ih₂ _ v S
    · exact ih₁ _ v S
  | goto f=>rfl
  | halt=>rfl
lemma cpt_to_fast {f:List Bool → List Bool} (hf:CPTs f) :
    ∃ M:Turing.TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f,
      ∀ i,Finite (M.tm.Γ i):=by
  classical
  obtain ⟨c⟩:=hf
  let _:DecidableEq c.tm.K:=c.tm.kDecidableEq
  let _:Fintype c.tm.K:=c.tm.kFin
  let _:Fintype c.tm.Λ := c.tm.ΛFin
  let _:Fintype c.tm.σ := c.tm.σFin
  let _:Fintype (c.tm.Γ c.tm.k₀):=c.tm.Γk₀Fin
  let T:∀ k:c.tm.K,Set (c.tm.Γ k):=fun k =>
    {s | k=c.tm.k₀∨k=c.tm.k₁∨(⟨k,s⟩ : Σ j,c.tm.Γ j) ∈ ⋃ l:c.tm.Λ,q22 (c.tm.m l)}
  let e₀:{s:c.tm.Γ c.tm.k₀ // s ∈ T c.tm.k₀} ≃ c.tm.Γ c.tm.k₀ :=
    { toFun:=Subtype.val
      invFun:=fun s=>⟨s,Or.inl rfl⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  let e₁:{s:c.tm.Γ c.tm.k₁ // s ∈ T c.tm.k₁} ≃ c.tm.Γ c.tm.k₁ :=
    { toFun:=Subtype.val
      invFun:=fun s=>⟨s,Or.inr (Or.inl rfl)⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  let hΓ0Fin:Fintype {s:c.tm.Γ c.tm.k₀ // s ∈ T c.tm.k₀}:=Fintype.ofEquiv _ e₀.symm
  let tm':Turing.FinTM2 :=
    { K:=c.tm.K
      kDecidableEq:=c.tm.kDecidableEq
      kFin:=c.tm.kFin
      k₀:=c.tm.k₀
      k₁:=c.tm.k₁
      Γ := fun k=>{s:c.tm.Γ k // s ∈ T k}
      Λ := c.tm.Λ
      main:=c.tm.main
      ΛFin:=c.tm.ΛFin
      σ := c.tm.σ
      initialState:=c.tm.initialState
      σFin:=c.tm.σFin
      Γk₀Fin:=hΓ0Fin
      m:=fun l=>q29 T (c.tm.m l) (fun k s hs=>Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l,hs⟩))) }
  have hFin:∀ j:tm'.K,Finite (tm'.Γ j):=by
    intro j
    by_cases h0:j=c.tm.k₀
    · subst h0;exact Finite.of_fintype _
    · by_cases h1:j=c.tm.k₁
      · subst h1
        have:Finite (c.tm.Γ c.tm.k₁):=Finite.of_equiv Bool c.outputAlphabet.symm
        exact Finite.of_equiv _ e₁.symm
      · have hUfin:(⋃ l:c.tm.Λ,q22 (c.tm.m l)).Finite :=
          Set.finite_iUnion fun l=>q110 (c.tm.m l)
        have:Finite ↥(⋃ l:c.tm.Λ,q22 (c.tm.m l)):=hUfin.to_subtype
        refine Finite.of_injective (f:=fun x:tm'.Γ j =>
            (⟨⟨j,x.1⟩,by
              rcases x.2 with h | h | h
              · exact (h0 h).elim
              · exact (h1 h).elim
              · exact h⟩ : ↥(⋃ l:c.tm.Λ,q22 (c.tm.m l)))) ?_
        intro x y hxy
        have h1':=congrArg (fun z=>z.1) hxy
        exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h1').2)
  have hstep:∀ cfg:tm'.Cfg,Option.map (q67 T) (tm'.step cfg)=c.tm.step (q67 T cfg):=by
    rintro ⟨l,v,S⟩
    cases l with
    | none=>rfl
    | some l =>
      change some (q67 T (Turing.TM2.stepAux (q29 T (c.tm.m l) _) v S)) =
        some (Turing.TM2.stepAux (c.tm.m l) v (fun k=>(S k).map Subtype.val))
      exact congrArg some (q125 T (c.tm.m l) _ v S)
  have hiter:∀ (steps:ℕ) (cfg:tm'.Cfg),
      Option.map (q67 T) ((flip bind tm'.step)^[steps] (some cfg)) =
        (flip bind c.tm.step)^[steps] (some (q67 T cfg)):=by
    intro steps
    induction steps with
    | zero=>intro cfg;rfl
    | succ steps ih =>
      intro cfg
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      cases hcur:(flip bind tm'.step)^[steps] (some cfg) with
      | none =>
        have hih:=ih cfg
        rw [hcur] at hih
        rw [← hih];rfl
      | some cfg' =>
        have hih:=ih cfg
        rw [hcur] at hih
        rw [← hih]
        exact hstep cfg'
  let M:Turing.TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f :=
    { tm:=tm'
      inputAlphabet:=e₀.trans c.inputAlphabet
      outputAlphabet:=e₁.trans c.outputAlphabet
      time:=c.time
      outputsFun:=fun a =>
        { steps:=(c.outputsFun a).steps
          evals_in_steps:=by
            have horig:=(c.outputsFun a).evals_in_steps
            have hinit:q67 T (Turing.initList tm' (a.map (e₀.trans c.inputAlphabet).invFun)) =
                Turing.initList c.tm (a.map c.inputAlphabet.invFun):=by
              simp only [q67,Turing.initList]
              congr 1;funext k
              by_cases hk:k=c.tm.k₀
              · subst hk;dsimp only [tm']
                simp only [↓reduceDIte,eq_mpr_eq_cast,cast_eq,List.map_map];rfl
              · dsimp only [tm']
                simp only [hk,↓reduceDIte,List.map_nil]
            have hhalt:q67 T (Turing.haltList tm' ((f a).map (e₁.trans c.outputAlphabet).invFun)) =
                Turing.haltList c.tm ((f a).map c.outputAlphabet.invFun):=by
              simp only [q67,Turing.haltList]
              congr 1;funext k
              by_cases hk:k=c.tm.k₁
              · subst hk;dsimp only [tm']
                simp only [↓reduceDIte,eq_mpr_eq_cast,cast_eq,List.map_map];rfl
              · dsimp only [tm']
                simp only [hk,↓reduceDIte,List.map_nil]
            apply Option.map_injective (q181 T)
            rw [hiter,hinit,horig]
            exact (congrArg some hhalt).symm
          steps_le_m:=(c.outputsFun a).steps_le_m } }
  exact ⟨M,hFin⟩
lemma q39 {f g:List Bool → List Bool} (hf:CPTs f) (h:∀ x,f x=g x):CPTs g:=by
  have:f=g:=funext h
  rwa [← this]
lemma q121 {g cnt arg:List Bool → List Bool} (k:ℕ)
    (hg:CPTs g) (hgl:∀ s,(g s).length ≤ s.length+k)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI:ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c k hgl
  exact q39 (cpt_comp (cpt_pair harg hcnt) hI) (fun _=>rfl)
lemma q213 {g cnt arg:List Bool → List Bool}
    (m:List Bool → ℕ) (a:ℕ)
    (hg:CPTs g)
    (hm:∀ y,m (g y) ≤ m y)
    (hgl:∀ y,(g y).length ≤ y.length+m y)
    (ha:∀ y,m y ≤ a * y.length+a)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI:ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
    Iter.iter_polyTime_measure g c m a hm hgl ha
  exact q39 (cpt_comp (cpt_pair harg hcnt) hI) (fun _=>rfl)
lemma q7 (a b:List Bool):(pairB a b).length=2 * a.length+b.length+1:=by
  simp [pairB,un];omega
lemma q0 (y:List Bool) :
    2 * (unpairB y).1.length+(unpairB y).2.length ≤ y.length:=by
  dsimp only [unpairB]
  have hsplit:y=y.takeWhile id++y.dropWhile id:=(List.takeWhile_append_dropWhile (p:=id) (l:=y)).symm
  have hylen:y.length=(y.takeWhile id).length+(y.dropWhile id).length:=by
    conv_lhs=>rw [hsplit]
    exact List.length_append
  set a:=(y.takeWhile id).length
  set t:=(y.dropWhile id).tail
  have htlen:t.length ≤ (y.dropWhile id).length:=by
    dsimp only [t];cases y.dropWhile id <;> simp
  have htake:(t.take a).length=min a t.length:=List.length_take
  have hdrop:(t.drop a).length=t.length - a:=List.length_drop
  omega
lemma q18 {g cnt arg:List Bool → List Bool} (c:ℕ)
    (hg:CPTs g)
    (hw:∀ y,(unpairB (g y)).1=(unpairB y).1)
    (hgl:∀ y,(g y).length ≤ y.length+c * (unpairB y).1.length+c)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  refine q213 (fun y=>c * (unpairB y).1.length+c) c hg
    (fun y=>by rw [hw y])
    (fun y=>by have:=hgl y;omega)
    (fun y=>by
      have h1:(unpairB y).1.length ≤ y.length:=by have:=q0 y;omega
      have h2:=Nat.mul_le_mul_left c h1
      omega)
    hcnt harg
def q47 (s:List Bool):List Bool:=List.replicate s.length true
lemma q152 (s:List Bool):(q47 s).length=s.length:=List.length_replicate
lemma q89:CPTs q47 :=
  fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some true)) (fun _=>none) () (fun s=>by
    induction s with
    | nil=>rfl
    | cons b l ih=>simp only [fstRun,q47,List.length_cons,List.replicate_succ];exact congrArg (true :: ·) ih)
def q79 (s:List Bool):List Bool :=
  pairB (unpairB s).1 ((unpairB s).2++(unpairB s).1)
lemma q169:CPTs q79 :=
  cpt_pairB2 cpt_unpairB1 (cpt_app2 cpt_unpairB2 cpt_unpairB1)
lemma q99 (a:List Bool):∀ k b,q79^[k] (pairB (q47 a) b)=pairB (q47 a) (b++un (k * a.length))
  | 0,b=>by simp [un]
  | k+1,b=>by
    rw [Function.iterate_succ_apply,q79,unpairB_pairB,q99 a k (b++q47 a)]
    congr 1
    simp [q47,un,List.append_assoc,← List.replicate_add,Nat.succ_mul,Nat.add_comm]
lemma q42 {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>mulU (u s) (v s)):=by
  have h1:CPTs (fun s=>q79^[(u s).length] (pairB (q47 (v s)) [])) :=
    q18 1 q169 (fun y=>by rw [q79,unpairB_pairB])
      (fun y=>by
        rw [q79,q7,List.length_append]
        have:=q0 y
        omega)
      hu (cpt_pairB2 (cpt_comp hv q89) (cpt_const []))
  have h2:=cpt_comp h1 cpt_unpairB2
  have heq:(fun s=>(unpairB (q79^[(u s).length] (pairB (q47 (v s)) []))).2)=(fun s=>mulU (u s) (v s)):=by
    funext s
    rw [q99,unpairB_pairB,List.nil_append];rfl
  rwa [heq] at h2
def q17 (s:List Bool):List Bool :=
  match s with
  | true :: _=>[true]
  | _=>[]
lemma q35:CPTs q17 :=
  fst_polyTime _ _ _
    (fun (st:Bool) (b:Bool)=>if st then (false,if b then some true else none) else (false,none))
    (fun _=>none) true (fun s=>by
      have hfalse:∀ l,fstRun (fun (st:Bool) (b:Bool) =>
          if st then (false,if b then some true else none) else (false,none))
          (fun _=>none) false l=[]:=by
        intro l;induction l with | nil=>rfl | cons b l ih=>simp [fstRun,ih]
      cases s with
      | nil=>rfl
      | cons b l=>cases b <;> simp [fstRun,q17,hfalse])
def q133 (s:List Bool):List Bool:=sel s [true] []
lemma q138:CPTs q133 :=
  cpt_sel cpt_id (cpt_const [true]) (cpt_const [])
def takeN (lenU xs:List Bool):List Bool :=
  (unpairB (q47 lenU++false :: xs)).1
def dropN' (lenU xs:List Bool):List Bool :=
  (unpairB (q47 lenU++false :: xs)).2
lemma q12 (lenU xs:List Bool):takeN lenU xs=xs.take lenU.length:=by
  have h1:(q47 lenU++false :: xs).takeWhile id=q47 lenU:=by
    simp [q47]
  have h2:(q47 lenU++false :: xs).dropWhile id=false :: xs:=by
    simp [q47]
  simp [takeN,unpairB,h1,h2,q152]
lemma q40 (lenU xs:List Bool):dropN' lenU xs=xs.drop lenU.length:=by
  have h1:(q47 lenU++false :: xs).takeWhile id=q47 lenU:=by
    simp [q47]
  have h2:(q47 lenU++false :: xs).dropWhile id=false :: xs:=by
    simp [q47]
  simp [dropN',unpairB,h1,h2,q152]
lemma q24 {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>takeN (u s) (v s)) :=
  q39 (cpt_comp (cpt_app2 (cpt_comp hu q89) (cpt_app2 (cpt_const [false]) hv)) cpt_unpairB1) (fun _=>rfl)
lemma cpt_dropN' {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>dropN' (u s) (v s)) :=
  q39 (cpt_comp (cpt_app2 (cpt_comp hu q89) (cpt_app2 (cpt_const [false]) hv)) cpt_unpairB2) (fun _=>rfl)

def val:List Bool → ℕ
  | []=>0
  | b :: l=>b.toNat+2 * val l
lemma q175 (k:ℕ) (hk:0 < k):k.bits.length=k.log2+1:=by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h2:k < 2
    · have hk1:k=1:=by omega
      subst hk1;decide
    · have hdiv_pos:0 < k / 2:=by omega
      have hdiv_lt:k / 2 < k:=Nat.div_lt_self hk (by omega)
      have hlog:k.log2=(k / 2).log2+1:=by
        rw [Nat.log2_def];simp [show 2 ≤ k by omega]
      have hbits:k.bits=(decide (k % 2=1)) :: (k / 2).bits:=by
        have hdecomp:k=Nat.bit (decide (k % 2=1)) (k / 2):=by
          cases hmod:k % 2 with
          | zero=>simp [Nat.bit];omega
          | succ r =>
            have hr:r=0:=by omega
            subst hr;simp [Nat.bit];omega
        conv_lhs=>rw [hdecomp]
        rw [Nat.bits_append_bit (k / 2) (decide (k % 2=1)) (fun h0=>by omega)]
      rw [hbits,List.length_cons,ih (k / 2) hdiv_lt hdiv_pos,hlog]
lemma q78 (z h:ℕ):z.testBit h=z.bits.getD h false:=by
  induction h generalizing z with
  | zero =>
    by_cases hz:z=0
    · subst hz;simp
    · have hdecomp:z=Nat.bit (decide (z % 2=1)) (z / 2):=by
        cases hmod:z % 2 with
        | zero=>simp [Nat.bit];omega
        | succ r =>
          have hr:r=0:=by omega
          subst hr;simp [Nat.bit];omega
      have hbits:z.bits=(decide (z % 2=1)) :: (z / 2).bits:=by
        conv_lhs=>rw [hdecomp]
        refine Nat.bits_append_bit (z / 2) (decide (z % 2=1)) fun h0 => ?_
        have hmod1:z % 2=1:=by omega
        simp [hmod1]
      rw [hbits]
      simp [Nat.testBit_zero]
  | succ h ih =>
    by_cases hz:z=0
    · subst hz;simp
    · have hdecomp:z=Nat.bit (decide (z % 2=1)) (z / 2):=by
        cases hmod:z % 2 with
        | zero=>simp [Nat.bit];omega
        | succ r =>
          have hr:r=0:=by omega
          subst hr;simp [Nat.bit];omega
      have hbits:z.bits=(decide (z % 2=1)) :: (z / 2).bits:=by
        conv_lhs=>rw [hdecomp]
        refine Nat.bits_append_bit (z / 2) (decide (z % 2=1)) fun h0 => ?_
        have hmod1:z % 2=1:=by omega
        simp [hmod1]
      rw [hbits,List.getD_cons_succ,← ih (z / 2),Nat.testBit_succ]
def q28:List Bool → List Bool
  | []=>[true]
  | false :: l=>true :: l
  | true :: l=>false :: q28 l
lemma q183 (l:List Bool):(q28 l).length ≤ l.length+1:=by
  induction l with
  | nil=>simp [q28]
  | cons b l ih=>cases b <;> simp [q28] <;> omega
lemma q163 (n:ℕ):q28 n.bits=(n+1).bits:=by
  induction n using Nat.binaryRec with
  | zero=>decide
  | bit b m ih =>
    cases b with
    | false =>
      by_cases hm:m=0
      · subst hm;decide
      · have h1:(Nat.bit false m).bits=false :: m.bits :=
          Nat.bits_append_bit m false (fun h=>(hm h).elim)
        have h2:Nat.bit false m+1=Nat.bit true m:=by simp [Nat.bit]
        have h3:(Nat.bit true m).bits=true :: m.bits :=
          Nat.bits_append_bit m true (fun _=>by simp)
        rw [h1,h2,h3,q28]
    | true =>
      have h1:(Nat.bit true m).bits=true :: m.bits :=
        Nat.bits_append_bit m true (fun _=>by simp)
      have h2:Nat.bit true m+1=Nat.bit false (m+1):=by simp [Nat.bit];omega
      have h3:(Nat.bit false (m+1)).bits=false :: (m+1).bits :=
        Nat.bits_append_bit (m+1) false (fun h=>by omega)
      rw [h1,h2,h3,q28,ih]
lemma q139:CPTs q28:=by
  let δ : Bool → Bool → Bool × Option Bool:=fun c b =>
    match c,b with
    | false,b=>(false,some b)
    | true,false=>(false,some true)
    | true,true=>(true,some false)
  let fin:Bool → Option Bool:=fun c=>if c then some true else none
  refine fst_polyTime _ _ _ δ fin true fun s => ?_
  have hfalse:∀ l,fstRun δ fin false l=l:=by
    intro l;induction l with | nil=>rfl | cons b r ih=>simp [fstRun,δ,fin,ih]
  have htrue:∀ l,fstRun δ fin true l=q28 l:=by
    intro l
    induction l with
    | nil=>rfl
    | cons b r ih=>cases b <;> simp [fstRun,δ,fin,q28,hfalse,ih]
  exact (htrue s).symm
def q48 (u:List Bool):List Bool:=q28^[u.length] []
lemma q71 (u:List Bool):q48 u=u.length.bits:=by
  dsimp only [q48]
  have h:∀ k,q28^[k] []=k.bits:=by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply',ih,q163]
  exact h u.length
lemma q41:CPTs q48 :=
  q121 1 q139 q183 cpt_id (cpt_const [])
def padW (wU x:List Bool):List Bool:=takeN wU (x++blank wU)
lemma q13 {uw ux:List Bool → List Bool} (hw:CPTs uw) (hx:CPTs ux) :
    CPTs (fun s=>padW (uw s) (ux s)) :=
  q24 hw (cpt_app2 hx (cpt_comp hw cpt_blank))
def natW (wU u:List Bool):List Bool:=padW wU (q48 u)
lemma q50 {uw uu:List Bool → List Bool} (hw:CPTs uw) (hu:CPTs uu) :
    CPTs (fun s=>natW (uw s) (uu s)) :=
  q13 hw (cpt_comp hu q41)
open PEqualNP.Library Lib.Machines Lib.Universal

def loopStep (f : List Bool → List Bool) (z : List Bool) : List Bool :=
  let a := unpairB z
  let b := unpairB a.2
  let c := unpairB b.2
  pairB a.1 (pairB b.1 (pairB (true :: c.1) (c.2 ++ takeN a.1 (f (pairB b.1 c.1)))))

def boundedMap (f : List Bool → List Bool) (cap env cnt : List Bool) : List Bool :=
  let z := (loopStep f)^[cnt.length] (pairB cap (pairB env (pairB [] [])))
  (unpairB (unpairB (unpairB z).2).2).2

theorem boundedMap_cpt {f cap env cnt : List Bool → List Bool}
    (hf : CPTs f) (hc : CPTs cap) (he : CPTs env) (hn : CPTs cnt) :
    CPTs (fun s => boundedMap f (cap s) (env s) (cnt s)) := by
  have h1 := cpt_unpairB1
  have h2 := cpt_unpairB2
  have he' := cpt_comp h2 h1
  have hb := cpt_comp h2 h2
  have hi := cpt_comp hb h1
  have ha := cpt_comp hb h2
  have step : CPTs (loopStep f) :=
    cpt_pairB2 h1 (cpt_pairB2 he' (cpt_pairB2 (cpt_app2 (cpt_const [true]) hi)
      (cpt_app2 ha (q24 h1 (cpt_comp (cpt_pairB2 he' hi) hf)))))
  have go := q18 5 step
    (fun s => by simp only [loopStep, unpairB_pairB]) (fun s => by
      dsimp only [loopStep]
      generalize ha : unpairB s = a
      generalize hb : unpairB a.2 = b
      generalize hc : unpairB b.2 = c
      have h1 := q0 s
      have h2 := q0 a.2
      have h3 := q0 b.2
      rw [ha] at h1
      rw [hb] at h2
      rw [hc] at h3
      have h4 : (takeN a.1 (f (pairB b.1 c.1))).length ≤ a.1.length := by
        rw [q12, List.length_take]
        exact Nat.min_le_left _ _
      rw [q7, q7, q7, List.length_cons, List.length_append]
      omega) hn (cpt_pairB2 hc (cpt_pairB2 he (cpt_const (pairB [] []))))
  exact cpt_comp (cpt_comp (cpt_comp go h2) h2) h2

theorem boundedMap_spec (f : List Bool → List Bool) (cap env cnt : List Bool) :
    boundedMap f cap env cnt = (List.range cnt.length).flatMap
      (fun i => takeN cap (f (pairB env (un i)))) := by
  have run (k : ℕ) : (loopStep f)^[k] (pairB cap (pairB env (pairB [] []))) =
      pairB cap (pairB env (pairB (un k)
        ((List.range k).flatMap (fun i => takeN cap (f (pairB env (un i))))))) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [loopStep, unpairB_pairB, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, un_succ]
  simp only [boundedMap, run, unpairB_pairB]

abbrev Bits := List Bool
abbrev cpt₂ (f : Bits → Bits → Bits) :=
  CPTs (fun z => f (unpairB z).1 (unpairB z).2)

theorem call₂ {f : Bits → Bits → Bits} {a b : Bits → Bits}
    (hf : cpt₂ f) (ha : CPTs a) (hb : CPTs b) : CPTs (fun z => f (a z) (b z)) :=
  q39 (cpt_comp (cpt_pairB2 ha hb) hf) (fun z => by simp [unpairB_pairB])

def flag (b : Bool) : Bits := if b then [true] else []

theorem flag_cases (b : Bool) : flag b = [] ↔ b = false := by
  cases b <;> decide

def flagOr (a b : Bits) : Bits := sel a (sel b [] [true]) [true]
def flagAnd (a b : Bits) : Bits := sel a [] (sel b [] [true])
def flagNot (a : Bits) : Bits := sel a [true] []
def flagLt (a b : Bits) : Bits := flagNot (flagNot (dropN' a b))
def bitAt (a b : Bits) : Bits := q17 (dropN' a b)

theorem flagOr_cpt : cpt₂ flagOr :=
  cpt_sel cpt_unpairB1 (cpt_sel cpt_unpairB2 (cpt_const []) (cpt_const [true])) (cpt_const [true])
theorem flagAnd_cpt : cpt₂ flagAnd :=
  cpt_sel cpt_unpairB1 (cpt_const []) (cpt_sel cpt_unpairB2 (cpt_const []) (cpt_const [true]))
theorem flagLt_cpt : cpt₂ flagLt :=
  cpt_comp (cpt_comp (cpt_dropN' cpt_unpairB1 cpt_unpairB2) q138) q138
theorem bitAt_cpt : cpt₂ bitAt :=
  cpt_comp (cpt_dropN' cpt_unpairB1 cpt_unpairB2) q35

theorem flagOr_spec (a b : Bool) : flagOr (flag a) (flag b) = flag (a || b) := by
  cases a <;> cases b <;> decide
theorem flagLt_spec (a b : Bits) : flagLt a b = flag (decide (a.length < b.length)) := by
  by_cases h : a.length < b.length
  · have ne : dropN' a b ≠ [] := by simpa [q40, List.drop_eq_nil_iff] using h
    simp [flagLt, flagNot, sel, ne, flag, h]
  · have eq : dropN' a b = [] := by simpa [q40, List.drop_eq_nil_iff] using Nat.le_of_not_gt h
    simp [flagLt, flagNot, sel, eq, flag, h]

theorem bitAt_spec (a b : Bits) : bitAt a b = flag (b.getD a.length false) := by
  rw [show b.getD a.length false = (b.drop a.length).getD 0 false by simp]
  unfold bitAt
  rw [q40]
  cases b.drop a.length with
  | nil => rfl
  | cons v l => cases v <;> rfl

def flagAny (f : Bits → Bits) (env cnt : Bits) : Bits :=
  flagNot (flagNot (boundedMap f [true] env cnt))

theorem flagAny_cpt {f env cnt : Bits → Bits}
    (hf : CPTs f) (he : CPTs env) (hn : CPTs cnt) :
    CPTs (fun z => flagAny f (env z) (cnt z)) :=
  cpt_comp (cpt_comp (boundedMap_cpt hf (cpt_const [true]) he hn) q138) q138

inductive Expr
  | lit : Bits → Expr
  | arg : Expr
  | outer : Expr → Expr
  | head : Expr → Expr
  | strip : Expr → Expr
  | append : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | drop : Expr → Expr → Expr
  | get : Expr → Expr → Expr
  | lt : Expr → Expr → Expr
  | bor : Expr → Expr → Expr
  | band : Expr → Expr → Expr
  | bnot : Expr → Expr
  | select : Expr → Expr → Expr → Expr
  | map : Expr → Expr → Expr → Expr
  | any : Expr → Expr → Expr
  | nbits : Expr → Expr
  | bin : Expr → Expr → Expr

def Expr.run : Expr → Bits → Bits
  | .lit b, _ => b
  | .arg, env => (unpairB env).2
  | .outer e, env => e.run (unpairB env).1
  | .head e, env => hd (e.run env)
  | .strip e, env => dropN (e.run env)
  | .append a b, env => a.run env ++ b.run env
  | .mul a b, env => mulU (a.run env) (b.run env)
  | .drop a b, env => dropN' (a.run env) (b.run env)
  | .get a b, env => bitAt (a.run env) (b.run env)
  | .lt a b, env => flagLt (a.run env) (b.run env)
  | .bor a b, env => flagOr (a.run env) (b.run env)
  | .band a b, env => flagAnd (a.run env) (b.run env)
  | .bnot a, env => flagNot (a.run env)
  | .select a b c, env => sel (a.run env) (b.run env) (c.run env)
  | .map cap cnt body, env => boundedMap body.run (cap.run env) env (cnt.run env)
  | .any cnt body, env => flagAny body.run env (cnt.run env)
  | .nbits a, env => q48 (a.run env)
  | .bin a b, env => natW (a.run env) (b.run env)

theorem Expr.fast (e : Expr) : CPTs e.run := by
  induction e with
  | lit b => exact cpt_const b
  | arg => exact cpt_unpairB2
  | outer _ h => simpa only [Expr.run] using cpt_comp cpt_unpairB1 h
  | head _ h => simpa only [Expr.run] using cpt_comp h cpt_hd
  | strip _ h => simpa only [Expr.run] using cpt_comp h cpt_dropN
  | append _ _ ha hb => exact cpt_app2 ha hb
  | mul _ _ ha hb => exact q42 ha hb
  | drop _ _ ha hb => exact cpt_dropN' ha hb
  | get _ _ ha hb => exact call₂ bitAt_cpt ha hb
  | lt _ _ ha hb => exact call₂ flagLt_cpt ha hb
  | bor _ _ ha hb => exact call₂ flagOr_cpt ha hb
  | band _ _ ha hb => exact call₂ flagAnd_cpt ha hb
  | bnot _ ha => simpa only [Expr.run, flagNot, q133] using cpt_comp ha q138
  | select _ _ _ ha hb hc => exact cpt_sel ha hb hc
  | map _ _ _ hc hn hb => exact boundedMap_cpt hb hc cpt_id hn
  | any _ _ hn hb => exact flagAny_cpt hb cpt_id hn
  | nbits _ ha => simpa only [Expr.run] using cpt_comp ha q41
  | bin _ _ ha hb => exact q50 ha hb

def readS (input : Expr) := input.head
def readN (input : Expr) := input.strip.head
def readP (input : Expr) := input.strip.strip.head
def readPB (input : Expr) := input.strip.strip.strip
def negHeader (input : Expr) := ((readP input).mul (readN input)).drop (readPB input)
def readQ (input : Expr) := (negHeader input).head
def readQB (input : Expr) := (negHeader input).strip
def afterRows (input : Expr) :=
  ((readQ input).mul ((readN input).append (readN input))).drop (readQB input)

def negA (input index : Expr) :=
  (index.mul ((readN input).append (readN input))).drop (readQB input)
def negB (input index : Expr) := (readN input).drop (negA input index)
def posBank (input row : Expr) := (row.mul (readN input)).drop (readPB input)
def inside (input row i j : Expr) := (i.get (posBank input row)).band (j.get (posBank input row))
def rawHeader (n : ℕ) := un n ++ [false]

theorem hd_header (n : ℕ) (tail : Bits) : hd (rawHeader n ++ tail) = un n := by
  simp [hd, rawHeader, un]

theorem strip_header (n : ℕ) (tail : Bits) : dropN (rawHeader n ++ tail) = tail := by
  simp [dropN, rawHeader, un]

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.Core

theorem bank_length {α β : Type*} (rows : List α) (bank : α → List β) (width : ℕ)
    (h : ∀ a ∈ rows, (bank a).length = width) : (rows.flatMap bank).length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp), ih (fun b hb => h b (by simp [hb])),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem bank_skip {α β : Type*} (rows : List α) (bank : α → List β) (width : ℕ)
    (h : ∀ a ∈ rows, (bank a).length = width) (tail : List β) :
    (rows.flatMap bank ++ tail).drop (rows.length * width) = tail := by
  rw [← bank_length rows bank width h]
  simp

theorem bank_access {α β : Type*} (rows : List α) (bank : α → List β) (width : ℕ)
    (h : ∀ a ∈ rows, (bank a).length = width) (tail : List β) (z : β) :
    ∀ (i j : ℕ) (hi : i < rows.length), j < width →
      (rows.flatMap bank ++ tail).getD (i * width + j) z = (bank rows[i]).getD j z := by
  induction rows with
  | nil => intro i j hi hj; simp at hi
  | cons a as ih =>
    intro i j hi hj
    have ha : (bank a).length = width := h a (by simp)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.append_assoc, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by omega)
    | succ i =>
      have bound : i < as.length := by simpa using hi
      have cut : (i+1)*width + j - (bank a).length = i*width+j := by rw [Nat.succ_mul, ha]; omega
      simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [Nat.succ_mul, ha]; omega), cut]
      exact ih (fun b hb => h b (by simp [hb])) i j bound hj

def bankBits {n : ℕ} (R : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i => decide (i ∈ R)

theorem bankBits_get {n : ℕ} (R : Finset (Fin n)) (i : Fin n) :
    (bankBits R).getD i false = decide (i ∈ R) := by
  simp [bankBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i.isLt]

end PEqualNP.Outside.L_meta_32581_aux.Core

namespace PEqualNP.Outside.L_meta_32581_aux.Core

end PEqualNP.Outside.L_meta_32581_aux.Core

namespace PEqualNP.Outside.L_meta_32581_aux.Core

end PEqualNP.Outside.L_meta_32581_aux.Core

namespace PEqualNP.Outside.L_meta_32581_aux.Core

def rep {n : ℕ} (p : Fin n → Fin n) (X : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ X ∧ p i ≠ i ∧ (p i ∉ X ∨ i < p i)

end PEqualNP.Outside.L_meta_32581_aux.Core

namespace PEqualNP.Outside.L_meta_32581_aux.Circuits
section
namespace L8.R012.TightReadOnce
open PEqualNP.CircuitLowerBounds
def a3 (gs:List Gate) (w:List Bool):List Bool :=
  gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) w
theorem a91 (C:Circuit) (x:List Bool):C.wires x=a3 C.gates x:=rfl
theorem a18 (gs gs':List Gate) (w:List Bool) :
    a3 (gs++gs') w=a3 gs' (a3 gs w):=by
  simp [a3,List.foldl_append]
theorem a39 (gs:List Gate):∀ w:List Bool,
    ∃ t:List Bool,a3 gs w=w++t∧t.length=gs.length:=by
  induction gs with
  | nil=>intro w;exact ⟨[],by simp [a3],rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i=>w.getD i false) :: t,?_,by simp [hl]⟩
    have:a3 (g :: gs) w
        = a3 gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
    rw [this,ht];simp
theorem a12 (gs:List Gate) (w:List Bool) :
    (a3 gs w).length=w.length+gs.length:=by
  obtain ⟨t,ht,hl⟩:=a39 gs w
  rw [ht];simp [hl]
theorem a28 (gs:List Gate) (w:List Bool) (i:ℕ) (h:i < w.length) :
    (a3 gs w).getD i false=w.getD i false:=by
  obtain ⟨t,ht,_⟩:=a39 gs w
  rw [ht,List.getD_append _ _ _ _ h]
def Ok (g:Gate):Prop :=
  g.inputs.length ≤ 2
variable {n:ℕ}
theorem a8 {α : Type} (L:List α) (S d : α) (j:ℕ) (h:j≠L.length) :
    (L++[S]).getD j d=L.getD j d:=by
  by_cases hj:j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]
theorem a7 {α : Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
  simp
def reads (g:Gate):List ℕ :=
  match g.op with
  | .not=>g.inputs.take 1
  | _=>g.inputs
theorem a84 (g:Gate):(reads g).length ≤ g.inputs.length:=by
  cases h:g.op <;> simp [reads,h,Nat.min_le_right]
def a9 (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
  ((reads g).map fun a=>L.getD a ∅).foldr (· ∪ ·) ∅
theorem a60 (l:List ℕ) (F:ℕ → Finset (Fin n)) (i:Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
  induction l with
  | nil=>simp
  | cons b l ih=>simp [ih]
theorem a27 (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
    i ∈ a9 L g↔∃ a ∈ reads g,i ∈ L.getD a ∅ :=
  a60 _ _ _
def a37 (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
  gs.foldl (fun L g=>L++[a9 L g]) L
def a6 (n:ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n=>{i}
def Agree (x y:Fin n → Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
  L.length=w.length∧w.length=w'.length ∧
    ∀ j:ℕ,(∀ i ∈ L.getD j ∅,x i=y i) → w.getD j false=w'.getD j false
theorem a56 (g:Gate) (w w':List Bool)
    (h:∀ a ∈ reads g,w.getD a false=w'.getD a false) :
    g.op.eval (g.inputs.map fun a=>w.getD a false) =
      g.op.eval (g.inputs.map fun a=>w'.getD a false):=by
  by_cases hn:g.op = .not
  · rw [hn]
    cases hi:g.inputs with
    | nil=>simp [GateOp.eval,hi]
    | cons a l =>
      have ha:=h a (by simp [reads,hn,hi])
      change (!w.getD a false) = !w'.getD a false
      rw [ha]
  · have he:g.inputs.map (fun a=>w.getD a false) =
        g.inputs.map (fun a=>w'.getD a false):=by
      apply List.map_congr_left
      intro a ha
      exact h a (by cases ho:g.op <;> simp_all [reads])
    rw [he]
theorem a40 (x y:Fin n → Bool) (gs:List Gate) :
    ∀ (L:List (Finset (Fin n))) (w w':List Bool),Agree x y L w w' →
      Agree x y (a37 gs L) (a3 gs w) (a3 gs w'):=by
  induction gs with
  | nil=>intro L w w' h;exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1,h2,h3⟩:=h
    apply ih (L++[a9 L g])
      (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
      (w'++[g.op.eval (g.inputs.map fun i=>w'.getD i false)])
    refine ⟨by simp [h1],by simp [h2],?_⟩
    intro j hj
    by_cases hjl:j=L.length
    · subst hjl
      rw [a7] at hj
      rw [h1,a7,h2,a7]
      apply a56
      intro a ha
      exact h3 a (fun i hi=>hj i ((a27 L g i).2 ⟨a,ha,hi⟩))
    · rw [a8 _ _ _ _ hjl] at hj
      rw [a8 _ _ _ _ (by omega),a8 _ _ _ _ (by omega)]
      exact h3 j hj
theorem a58 (x y:Fin n → Bool) :
    Agree x y (a6 n) (List.ofFn x) (List.ofFn y):=by
  refine ⟨by simp [a6],by simp,?_⟩
  intro j hj
  by_cases hjn:j < n
  · have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [a6,hjn])
    simp [hjn,hx]
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by simp;omega)]
def Cnt (t:ℕ) (L:List (Finset (Fin n))):Prop :=
  ∀ W:Finset ℕ,(W.biUnion fun j=>L.getD j ∅).card ≤ t+W.card
theorem a47:Cnt 0 (a6 n):=by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add,Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn:j < n
  · simp [a6,hjn]
  · rw [List.getD_eq_default _ _ (by simp [a6];omega)];simp
theorem a87 (t:ℕ) (L:List (Finset (Fin n))) (g:Gate) (hg:g.inputs.length ≤ 2)
    (h:Cnt t L):Cnt (t+1) (L++[a9 L g]):=by
  intro W
  by_cases hW:L.length ∈ W
  · have hsub:(W.biUnion fun j=>(L++[a9 L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j=>L.getD j ∅):=by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j,hjW,hij⟩:=hi
      by_cases hjl:j=L.length
      · subst hjl
        rw [a7] at hij
        obtain ⟨a,ha,hia⟩:=(a27 L g i).1 hij
        exact ⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 ha),hia⟩
      · rw [a8 _ _ _ _ hjl] at hij
        exact ⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl,hjW⟩),hij⟩
    have hc1:(W.erase L.length ∪ (reads g).toFinset).card ≤ (W.card - 1)+2:=by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) (le_trans (a84 g) hg)) _
    have hWpos:1 ≤ W.card:=Finset.card_pos.2 ⟨_,hW⟩
    have:=h (W.erase L.length ∪ (reads g).toFinset)
    have:=Finset.card_le_card hsub
    omega
  · have heq:(W.biUnion fun j=>(L++[a9 L g]).getD j ∅)
        = (W.biUnion fun j=>L.getD j ∅):=by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact a8 _ _ _ _ (fun e=>hW (e ▸ hj))
    rw [heq]
    have:=h W
    omega
theorem a53 (gs:List Gate):∀ (t:ℕ) (L:List (Finset (Fin n))),
    (∀ g ∈ gs,Ok g) → Cnt t L → Cnt (t+gs.length) (a37 gs L):=by
  induction gs with
  | nil=>intro t L _ h;exact h
  | cons g gs ih =>
    intro t L hok h
    have:=ih (t+1) (L++[a9 L g]) (fun g' hg'=>hok g' (List.mem_cons_of_mem _ hg'))
      (a87 t L g (hok g List.mem_cons_self) h)
    rw [List.length_cons,show t+(gs.length+1)=t+1+gs.length by omega]
    exact this
theorem a20 (C:Circuit) (n k w:Nat)
    (hk:k ≤ C.gates.length) (hw:w < n+k) (x:Fin n → Bool) :
    (C.wires (List.ofFn x)).getD w false =
      (a3 (C.gates.take k) (List.ofFn x)).getD w false:=by
  change (a3 C.gates (List.ofFn x)).getD w false=_
  conv_lhs=>rw [← List.take_append_drop k C.gates]
  rw [a18]
  apply a28
  rw [a12]
  simpa [List.length_take,Nat.min_eq_left hk] using hw
theorem a70 (C:Circuit) (n k w:Nat)
    (hk:k ≤ C.gates.length) (hw:w < n+k)
    (hfan:∀ g ∈ C.gates,g.inputs.length ≤ 2) :
    ∃ S:Finset (Fin n),S.card ≤ k+1 ∧
      ∀ x y:Fin n → Bool,(∀ i ∈ S,x i=y i) →
        (C.wires (List.ofFn x)).getD w false =
          (C.wires (List.ofFn y)).getD w false:=by
  let S:=(a37 (C.gates.take k) (a6 n)).getD w ∅
  refine ⟨S,?_,?_⟩
  · have hc:=a53 (C.gates.take k) 0 (a6 n)
      (fun g hg=>hfan g (List.mem_of_mem_take hg)) a47 {w}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,
      List.length_take,Nat.min_eq_left hk] using hc
  · intro x y heq
    rw [a20 C n k w hk hw x,a20 C n k w hk hw y]
    exact (a40 x y (C.gates.take k) _ _ _ (a58 x y)).2.2 w heq
theorem a41 (C:Circuit) (n k w:Nat)
    (hk:k ≤ C.gates.length) (hw:w < n+k)
    (hfan:∀ g ∈ C.gates,g.inputs.length ≤ 2)
    (E:Finset (Fin n))
    (hsens:∀ i ∈ E,∃ x y:Fin n → Bool,
      (∀ j,j≠i → x j=y j) ∧
        (C.wires (List.ofFn x)).getD w false ≠
          (C.wires (List.ofFn y)).getD w false) :
    E.card ≤ k+1:=by
  obtain ⟨S,hcard,hdep⟩:=a70 C n k w hk hw hfan
  apply le_trans (Finset.card_le_card (t:=S) ?_) hcard
  intro i hi
  by_contra hni
  obtain ⟨x,y,hxy,hne⟩:=hsens i hi
  apply hne (hdep x y ?_)
  intro j hj
  apply hxy j
  intro hji
  subst j
  exact hni hj
def RO (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  ∀ Q:Finset (Fin n) → ((Fin n → Bool) → Bool) → Prop,
    (∀ i:Fin n,Q {i} (fun x=>x i)) →
    (∀ A B a b,Disjoint A B → Q A a → Q B b →
      Q (A ∪ B) (fun x=>a x && b x)∧Q (A ∪ B) (fun x=>a x || b x)) → Q S f
theorem a34 (i:Fin n):RO {i} (fun x=>x i):=fun _ hl _=>hl i
theorem ro_and {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) :
    RO (A ∪ B) (fun x=>a x && b x) :=
  fun Q hl hj=>(hj A B a b hd (ha Q hl hj) (hb Q hl hj)).1
theorem ro_or {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b) :
    RO (A ∪ B) (fun x=>a x || b x) :=
  fun Q hl hj=>(hj A B a b hd (ha Q hl hj) (hb Q hl hj)).2
def Fam (L:List (Finset (Fin n))) (F:ℕ → (Fin n → Bool) → Bool) (W:Finset ℕ):Prop :=
  (∀ w ∈ W,RO (L.getD w ∅) (F w)) ∧
  (∀ w ∈ W,∀ v ∈ W,w≠v → Disjoint (L.getD w ∅) (L.getD v ∅))
def Tight (t:ℕ) (L:List (Finset (Fin n))) (F:ℕ → (Fin n → Bool) → Bool):Prop :=
  ∀ W:Finset ℕ,(W.biUnion fun j=>L.getD j ∅).card=t+W.card → Fam L F W
theorem a71:Tight 0 (a6 n) (fun j x=>(List.ofFn x).getD j false):=by
  intro W heq
  have hvalid:∀ j ∈ W,j < n:=by
    intro j hj
    by_contra hn
    have hz:(a6 n).getD j ∅ = ∅ :=
      List.getD_eq_default _ _ (by simp [a6];omega)
    have he:=heq
    rw [← Finset.insert_erase hj,Finset.biUnion_insert,hz,Finset.empty_union] at he
    rw [Finset.insert_erase hj] at he
    have hc:=a47 (n:=n) (W.erase j)
    have hcard:=Finset.card_erase_add_one hj
    omega
  constructor
  · intro j hj
    have hv:=hvalid j hj
    have hs:(a6 n).getD j ∅ = {⟨j,hv⟩}:=by simp [a6,hv]
    have hf:(fun x:Fin n → Bool=>(List.ofFn x).getD j false)=(fun x=>x ⟨j,hv⟩):=by
      funext x;simp [hv]
    rw [hs]
    change RO {⟨j,hv⟩} (fun x:Fin n → Bool=>(List.ofFn x).getD j false)
    rw [hf]
    exact a34 _
  · intro j hj k hk hne
    have hjn:=hvalid j hj
    have hkn:=hvalid k hk
    simpa [a6,hjn,hkn,Fin.ext_iff] using hne
theorem a78 (L:List (Finset (Fin n))) (g:Gate) (W:Finset ℕ)
    (hW:L.length ∈ W) :
    (W.biUnion fun j=>(L++[a9 L g]).getD j ∅) =
      ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j=>L.getD j ∅):=by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_biUnion] at hi ⊢
    obtain ⟨j,hjW,hij⟩:=hi
    by_cases hjl:j=L.length
    · subst hjl
      rw [a7] at hij
      obtain ⟨a,ha,hia⟩:=(a27 L g i).1 hij
      exact ⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 ha),hia⟩
    · rw [a8 _ _ _ _ hjl] at hij
      exact ⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl,hjW⟩),hij⟩
  · intro hi
    obtain ⟨j,hj,hi⟩:=Finset.mem_biUnion.mp hi
    rcases Finset.mem_union.mp hj with hj | hj
    · refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_of_mem_erase hj,?_⟩
      rw [a8 _ _ _ _ (Finset.ne_of_mem_erase hj)]
      exact hi
    · refine Finset.mem_biUnion.mpr ⟨L.length,hW,?_⟩
      rw [a7]
      exact (a27 L g i).mpr ⟨j,List.mem_toFinset.mp hj,hi⟩
theorem a62 (g:Gate)
    (ho:g.op = .and∨g.op = .or∨g.op = .not)
    (hlen:g.inputs.length ≤ 2) (hcard:(reads g).toFinset.card=2) :
    ∃ a b,g.inputs=[a,b]∧a≠b∧(g.op = .and∨g.op = .or):=by
  have hn:g.op ≠ .not:=by
    intro hn
    have hc:=List.toFinset_card_le (reads g)
    have hl:(reads g).length ≤ 1:=by simp [reads,hn]
    omega
  have hop:g.op = .and∨g.op = .or:=by rcases ho with h | h | h <;> simp_all
  have hr:reads g=g.inputs:=by rcases hop with h | h <;> simp [reads,h]
  rw [hr] at hcard
  rcases hi:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
  · simp [hi] at hcard
  · simp [hi] at hcard
  · refine ⟨a,b,rfl,?_,hop⟩
    intro hab
    simp [hi,hab] at hcard
  · simp [hi] at hlen
def nextF (L:List (Finset (Fin n))) (F:ℕ → (Fin n → Bool) → Bool) (g:Gate)
    (j:ℕ) (x:Fin n → Bool):Bool :=
  if j=L.length then g.op.eval (g.inputs.map fun a=>F a x) else F j x
theorem a80 (t:ℕ) (L:List (Finset (Fin n))) (F:ℕ → (Fin n → Bool) → Bool)
    (g:Gate) (ho:g.op = .and∨g.op = .or∨g.op = .not) (hlen:g.inputs.length ≤ 2)
    (hc:Cnt t L) (ht:Tight t L F) :
    Tight (t+1) (L++[a9 L g]) (nextF L F g):=by
  intro W heq
  have hW:L.length ∈ W:=by
    by_contra hn
    have hU:(W.biUnion fun j=>(L++[a9 L g]).getD j ∅) =
        (W.biUnion fun j=>L.getD j ∅):=by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact a8 _ _ _ _ (fun h=>hn (h ▸ hj))
    rw [hU] at heq
    have:=hc W
    omega
  let E:=W.erase L.length
  let B:=(reads g).toFinset
  let P:=E ∪ B
  have hEc:E.card+1=W.card:=Finset.card_erase_add_one hW
  have hBc:B.card ≤ 2:=le_trans (List.toFinset_card_le _) (le_trans (a84 g) hlen)
  have hPc:P.card ≤ E.card+B.card:=Finset.card_union_le _ _
  have hU:(W.biUnion fun j=>(L++[a9 L g]).getD j ∅) =
      (P.biUnion fun j=>L.getD j ∅):=a78 L g W hW
  rw [hU] at heq
  have hcP:=hc P
  have hB2:B.card=2:=by omega
  have hPexact:P.card=E.card+B.card:=by omega
  have hTexact:(P.biUnion fun j=>L.getD j ∅).card=t+P.card:=by omega
  have hEB:Disjoint E B:=Finset.card_union_eq_card_add_card.mp hPexact
  obtain ⟨a,b,hin,hab,hop⟩:=a62 g ho hlen hB2
  have hreads:reads g=[a,b]:=by rcases hop with h | h <;> simp [reads,h,hin]
  have haB:a ∈ B:=by simp [B,hreads]
  have hbB:b ∈ B:=by simp [B,hreads]
  have haP:a ∈ P:=Finset.mem_union_right _ haB
  have hbP:b ∈ P:=Finset.mem_union_right _ hbB
  have hF:=ht P hTexact
  have hEP:E ⊆ P:=Finset.subset_union_left
  have hneA:∀ w ∈ E,w≠a:=by
    intro w hw hwa;subst w
    exact Finset.disjoint_left.mp hEB hw haB
  have hneB:∀ w ∈ E,w≠b:=by
    intro w hw hwb;subst w
    exact Finset.disjoint_left.mp hEB hw hbB
  have hS:a9 L g=L.getD a ∅ ∪ L.getD b ∅ := by simp [a9,hreads]
  have hnew:RO (a9 L g) (nextF L F g L.length):=by
    rw [hS]
    have hd:=hF.2 a haP b hbP hab
    rcases hop with hop | hop
    · have hf:nextF L F g L.length=(fun x=>F a x && F b x):=by
        funext x;simp [nextF,hin,hop,GateOp.eval]
      rw [hf];exact ro_and hd (hF.1 a haP) (hF.1 b hbP)
    · have hf:nextF L F g L.length=(fun x=>F a x || F b x):=by
        funext x;simp [nextF,hin,hop,GateOp.eval]
      rw [hf];exact ro_or hd (hF.1 a haP) (hF.1 b hbP)
  have hother:∀ w ∈ E,(L++[a9 L g]).getD w ∅ = L.getD w ∅ :=
    fun w hw=>a8 _ _ _ _ (Finset.ne_of_mem_erase hw)
  have hnewdis:∀ w ∈ E,Disjoint (a9 L g) (L.getD w ∅):=by
    intro w hw
    rw [hS,Finset.disjoint_union_left]
    exact ⟨hF.2 a haP w (hEP hw) (hneA w hw).symm,
      hF.2 b hbP w (hEP hw) (hneB w hw).symm⟩
  constructor
  · intro w hw
    by_cases hwk:w=L.length
    · subst w
      rw [a7]
      exact hnew
    · have hwE:w ∈ E:=Finset.mem_erase.mpr ⟨hwk,hw⟩
      rw [hother w hwE]
      have hf:nextF L F g w=F w:=by funext x;simp [nextF,hwk]
      rw [hf]
      exact hF.1 w (hEP hwE)
  · intro w hw v hv hne
    by_cases hwk:w=L.length
    · subst w
      have hvE:v ∈ E:=Finset.mem_erase.mpr ⟨hne.symm,hv⟩
      rw [a7,hother v hvE]
      exact hnewdis v hvE
    · have hwE:w ∈ E:=Finset.mem_erase.mpr ⟨hwk,hw⟩
      rw [hother w hwE]
      by_cases hvk:v=L.length
      · subst v
        rw [a7]
        exact (hnewdis w hwE).symm
      · have hvE:v ∈ E:=Finset.mem_erase.mpr ⟨hvk,hv⟩
        rw [hother v hvE]
        exact hF.2 w (hEP hwE) v (hEP hvE) hne
theorem a59 (gs:List Gate):∀ (t:ℕ) (L:List (Finset (Fin n)))
    (v:(Fin n → Bool) → List Bool),(∀ x,(v x).length=L.length) →
    (∀ g ∈ gs,(g.op = .and∨g.op = .or∨g.op = .not)∧g.inputs.length ≤ 2) →
    Cnt t L → Tight t L (fun j x=>(v x).getD j false) →
    Tight (t+gs.length) (a37 gs L) (fun j x=>(a3 gs (v x)).getD j false):=by
  induction gs with
  | nil=>intro t L v hv _ hc ht;exact ht
  | cons g gs ih =>
    intro t L v hv hg hc ht
    let v':=fun x:Fin n → Bool=>v x++[g.op.eval (g.inputs.map fun a=>(v x).getD a false)]
    have hv':∀ x,(v' x).length=(L++[a9 L g]).length:=by
      intro x;simp [v',hv x]
    have hf:(fun j x=>(v' x).getD j false) =
        nextF L (fun j x=>(v x).getD j false) g:=by
      funext j x
      by_cases hj:j=L.length
      · subst j
        simp only [nextF,ite_true]
        dsimp only [v']
        rw [← hv x,a7]
      · simp only [nextF,hj,ite_false]
        exact a8 _ _ _ _ (by rw [hv x];exact hj)
    have hgg:=hg g List.mem_cons_self
    have ht':Tight (t+1) (L++[a9 L g]) (fun j x=>(v' x).getD j false):=by
      rw [hf]
      exact a80 t L _ g hgg.1 hgg.2 hc ht
    have hres:=ih (t+1) (L++[a9 L g]) v' hv'
      (fun g' h=>hg g' (List.mem_cons_of_mem g h)) (a87 t L g hgg.2 hc) ht'
    simpa only [List.length_cons,show t+(gs.length+1)=t+1+gs.length by omega,
      a37,a3,List.foldl_cons,v'] using hres
theorem a65 (C:Circuit) (n k w:Nat)
    (hk:k ≤ C.gates.length) (hw:w < n+k)
    (hfan:∀ g ∈ C.gates,(g.op = .and∨g.op = .or∨g.op = .not)∧g.inputs.length ≤ 2)
    (E:Finset (Fin n)) (hE:E.card=k+1)
    (hsens:∀ i ∈ E,∃ x y:Fin n → Bool,
      (∀ j,j≠i → x j=y j) ∧
      (C.wires (List.ofFn x)).getD w false≠(C.wires (List.ofFn y)).getD w false) :
    RO E (fun x=>(C.wires (List.ofFn x)).getD w false):=by
  let gs:=C.gates.take k
  let L:=a37 gs (a6 n)
  let S:=L.getD w ∅
  have hlen:gs.length=k:=by simp [gs,List.length_take,Nat.min_eq_left hk]
  have hfan':∀ g ∈ gs,(g.op = .and∨g.op = .or∨g.op = .not)∧g.inputs.length ≤ 2 :=
    fun g hg=>hfan g (List.mem_of_mem_take hg)
  have hc:=a53 gs 0 (a6 n) (fun g hg=>(hfan' g hg).2) a47
  have hSc:S.card ≤ k+1:=by
    have:=hc {w}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,hlen] using this
  have hdep:∀ x y:Fin n → Bool,(∀ i ∈ S,x i=y i) →
      (C.wires (List.ofFn x)).getD w false=(C.wires (List.ofFn y)).getD w false:=by
    intro x y hxy
    rw [a20 C n k w hk hw x,a20 C n k w hk hw y]
    exact (a40 x y gs _ _ _ (a58 x y)).2.2 w hxy
  have hsub:E ⊆ S:=by
    intro i hi
    by_contra hni
    obtain ⟨x,y,hxy,hne⟩:=hsens i hi
    apply hne (hdep x y ?_)
    intro j hj
    exact hxy j (fun h=>hni (h ▸ hj))
  have hES:E=S:=Finset.eq_of_subset_of_card_le hsub (by omega)
  have hT:=a59 gs 0 (a6 n) (fun x=>List.ofFn x)
    (fun x=>by simp [a6]) hfan' a47 a71
  have heq:(({w}:Finset ℕ).biUnion fun j=>L.getD j ∅).card=(0+gs.length)+({w}:Finset ℕ).card:=by
    have hS:S.card=k+1:=by rw [←hES];exact hE
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,hlen] using hS
  have hR:=(hT {w} heq).1 w (Finset.mem_singleton_self w)
  change RO S _ at hR
  rw [←hES] at hR
  have hf:(fun x:Fin n → Bool=>(a3 gs (List.ofFn x)).getD w false) =
      (fun x=>(C.wires (List.ofFn x)).getD w false):=by
    funext x;exact (a20 C n k w hk hw x).symm
  change RO E (fun x:Fin n → Bool=>(a3 gs (List.ofFn x)).getD w false) at hR
  rw [hf] at hR
  exact hR
end L8.R012.TightReadOnce
namespace L8.R012.ReadOncePath
open L8.R012.TightReadOnce
variable {n:ℕ} {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
theorem a89 (h:RO S f) (x:Fin n → Bool) (hx:∀ i ∈ S,x i=false):f x=false:=by
  apply h (fun S f=>∀ x,(∀ i ∈ S,x i=false) → f x=false) ?_ ?_ x hx
  · intro i x hx;exact hx i (Finset.mem_singleton_self _)
  · intro A B a b hd ha hb
    constructor <;> intro x hx
    · dsimp only
      rw [ha x (fun i hi=>hx i (Finset.mem_union_left _ hi)),
        hb x (fun i hi=>hx i (Finset.mem_union_right _ hi))];rfl
    · dsimp only
      rw [ha x (fun i hi=>hx i (Finset.mem_union_left _ hi)),
        hb x (fun i hi=>hx i (Finset.mem_union_right _ hi))];rfl
theorem a82 (h:RO S f) (x y:Fin n → Bool) (hx:∀ i ∈ S,x i=y i):f x=f y:=by
  apply h (fun S f=>∀ x y,(∀ i ∈ S,x i=y i) → f x=f y) ?_ ?_ x y hx
  · intro i x y hx;exact hx i (Finset.mem_singleton_self _)
  · intro A B a b hd ha hb
    constructor <;> intro x y hx <;> dsimp only <;>
      rw [ha x y (fun i hi=>hx i (Finset.mem_union_left _ hi)),
        hb x y (fun i hi=>hx i (Finset.mem_union_right _ hi))]
theorem a63 (h:RO S f) (x y:Fin n → Bool)
    (hxy:∀ i,x i=true → y i=true) (hf:f x=true):f y=true:=by
  apply h (fun _ f=>∀ x y,(∀ i,x i=true → y i=true) → f x=true → f y=true) ?_ ?_ x y hxy hf
  · intro i x y hxy hf;exact hxy i hf
  · intro A B a b hd ha hb
    constructor
    · intro x y hxy hf
      simp only [Bool.and_eq_true] at hf ⊢
      exact ⟨ha x y hxy hf.1,hb x y hxy hf.2⟩
    · intro x y hxy hf
      simp only [Bool.or_eq_true] at hf ⊢
      exact hf.elim (fun h=>Or.inl (ha x y hxy h)) (fun h=>Or.inr (hb x y hxy h))
def pair (i j:Fin n):Fin n → Bool:=fun k=>decide (k=i∨k=j)
def single (i:Fin n):Fin n → Bool:=fun k=>decide (k=i)
theorem a54 (i j:Fin n):pair i j=pair j i:=by funext k;simp [pair,or_comm]
theorem a66 (h:RO S f) (i j:Fin n) (hi:i ∉ S) (hj:j ∉ S):f (pair i j)=false:=by
  apply a89 h
  intro k hk
  simp only [pair,decide_eq_false_iff_not,not_or]
  exact ⟨fun hki=>hi (hki ▸ hk),fun hkj=>hj (hkj ▸ hk)⟩
theorem a26 (h:RO S f) (i j:Fin n) (hj:j ∉ S) :
    f (pair i j)=f (single i):=by
  apply a82 h
  intro k hk
  have hkj:k≠j:=fun hkj=>hj (hkj ▸ hk)
  simp [pair,single,hkj]
theorem a45 (h:RO S f) (i j:Fin n) (hi:i ∉ S) :
    f (pair i j)=f (single j):=by rw [a54];exact a26 h j i hi
end L8.R012.ReadOncePath
namespace L8.R017
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {n:ℕ}
def NoSingle (f:(Fin n → Bool) → Bool):Prop:=∀ i,f (single i)=false
def a17 (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  ∀ i ∈ S,∃ j ∈ S,f (pair i j)=true
def a76 (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  ∀ x,f x=true↔∃ i ∈ S,∃ j ∈ S,f (pair i j)=true∧x i=true∧x j=true
theorem a75 {i j:Fin n} {x:Fin n → Bool} (hi:x i=true) (hj:x j=true) :
    ∀ t,pair i j t=true → x t=true:=by
  intro t ht
  have:t=i∨t=j:=by simpa [pair] using ht
  rcases this with rfl | rfl <;> assumption
theorem a42 {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (x:Fin n → Bool) (hx:f x=true):∃ i ∈ S,x i=true:=by
  by_contra hn
  have hz:∀ i ∈ S,x i=false:=by
    intro i hi
    have h:x i≠true:=fun ht=>hn ⟨i,hi,ht⟩
    exact Bool.eq_false_iff.mpr h
  have h:=a89 hf x hz
  rw [hx] at h
  contradiction
theorem a21 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hc:a17 (A ∪ B) (fun x=>a x && b x)) :
    (∀ i ∈ A,a (single i)=true)∧(∀ j ∈ B,b (single j)=true):=by
  constructor
  · intro i hi
    obtain ⟨j,hj,hp⟩:=hc i (Finset.mem_union_left _ hi)
    have hia:i ∉ B:=Finset.disjoint_left.mp hd hi
    have hja:j ∉ A:=by
      intro hjA
      have hjB:j ∉ B:=Finset.disjoint_left.mp hd hjA
      have hz:=a66 hb i j hia hjB
      simp only [hz,Bool.and_false] at hp
      contradiction
    have hpA:a (pair i j)=true:=(by simpa only [Bool.and_eq_true] using hp:a (pair i j)=true∧b (pair i j)=true).1
    rwa [a26 ha i j hja] at hpA
  · intro i hi
    obtain ⟨j,hj,hp⟩:=hc i (Finset.mem_union_right _ hi)
    have hia:i ∉ A:=Finset.disjoint_right.mp hd hi
    have hja:j ∉ B:=by
      intro hjB
      have hjA:j ∉ A:=Finset.disjoint_right.mp hd hjB
      have hz:=a66 ha i j hia hjA
      simp only [hz,Bool.false_and] at hp
      contradiction
    have hpB:b (pair i j)=true:=(by simpa only [Bool.and_eq_true] using hp:a (pair i j)=true∧b (pair i j)=true).2
    rwa [a26 hb i j hja] at hpB
theorem a51 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hs:NoSingle (fun x=>a x || b x))
    (hc:a17 (A ∪ B) (fun x=>a x || b x)):a17 A a:=by
  intro i hi
  obtain ⟨j,hj,hp⟩:=hc i (Finset.mem_union_left _ hi)
  have hia:i ∉ B:=Finset.disjoint_left.mp hd hi
  have hsA:∀ t,a (single t)=false:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).1
  have hsB:∀ t,b (single t)=false:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).2
  have hpA:a (pair i j)=true:=by
    have hp':a (pair i j)=true∨b (pair i j)=true:=by simpa only [Bool.or_eq_true] using hp
    rcases hp' with h | h
    · exact h
    · rw [a45 hb i j hia,hsB j] at h
      contradiction
  have hjA:j ∈ A:=by
    by_contra hjA
    rw [a26 ha i j hjA,hsA i] at hpA
    contradiction
  exact ⟨j,hjA,hpA⟩
theorem a43 {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hs:NoSingle f) (hc:a17 S f):a76 S f:=by
  let Q:=fun (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool)=>RO S f∧(NoSingle f → a17 S f → a76 S f)
  have hQ:Q S f:=hf Q (by
    intro i
    refine ⟨a34 i,?_⟩
    intro hs hc
    have h:=hs i
    simp [single] at h) (by
    intro A B a b hd ha hb
    constructor
    · refine ⟨ro_and hd ha.1 hb.1,?_⟩
      intro hs hc x
      constructor
      · intro hx
        obtain ⟨hi,hj⟩:=a21 hd ha.1 hb.1 hc
        obtain ⟨i,hiA,hxi⟩:=a42 ha.1 x (by simpa only [Bool.and_eq_true] using hx:a x=true∧b x=true).1
        obtain ⟨j,hjB,hxj⟩:=a42 hb.1 x (by simpa only [Bool.and_eq_true] using hx:a x=true∧b x=true).2
        refine ⟨i,Finset.mem_union_left _ hiA,j,Finset.mem_union_right _ hjB,?_,hxi,hxj⟩
        have hjA:j ∉ A:=Finset.disjoint_right.mp hd hjB
        have hiB:i ∉ B:=Finset.disjoint_left.mp hd hiA
        dsimp only
        rw [a26 ha.1 i j hjA,a45 hb.1 i j hiB,hi i hiA,hj j hjB]
        rfl
      · rintro ⟨i,hi,j,hj,hp,hxi,hxj⟩
        exact a63 (ro_and hd ha.1 hb.1) _ _ (a75 hxi hxj) hp
    · refine ⟨ro_or hd ha.1 hb.1,?_⟩
      intro hs hc x
      have hsA:NoSingle a:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).1
      have hsB:NoSingle b:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).2
      have hcA:=a51 hd ha.1 hb.1 hs hc
      have hcB:a17 B b:=by
        have hs':NoSingle (fun x=>b x || a x):=by simpa only [Bool.or_comm] using hs
        have hc':a17 (B ∪ A) (fun x=>b x || a x):=by
          simpa only [Finset.union_comm,Bool.or_comm] using hc
        exact a51 hd.symm hb.1 ha.1 hs' hc'
      constructor
      · intro hx
        have hx':a x=true∨b x=true:=by simpa only [Bool.or_eq_true] using hx
        rcases hx' with h | h
        · obtain ⟨i,hi,j,hj,hp,hxi,hxj⟩:=(ha.2 hsA hcA x).mp h
          refine ⟨i,Finset.mem_union_left _ hi,j,Finset.mem_union_left _ hj,?_,hxi,hxj⟩
          simp only [hp,Bool.true_or]
        · obtain ⟨i,hi,j,hj,hp,hxi,hxj⟩:=(hb.2 hsB hcB x).mp h
          refine ⟨i,Finset.mem_union_right _ hi,j,Finset.mem_union_right _ hj,?_,hxi,hxj⟩
          simp only [hp,Bool.or_true]
      · rintro ⟨i,hi,j,hj,hp,hxi,hxj⟩
        exact a63 (ro_or hd ha.1 hb.1) _ _ (a75 hxi hxj) hp)
  exact hQ.2 hs hc
end L8.R017
namespace L8.R017
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {n:ℕ}
theorem a4 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hs:NoSingle (fun x=>a x || b x))
    {i j:Fin n} (hi:i ∈ A) (hp:(a (pair i j) || b (pair i j))=true) :
    j ∈ A∧a (pair i j)=true:=by
  have hiB:i ∉ B:=Finset.disjoint_left.mp hd hi
  have hsA:∀ t,a (single t)=false:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).1
  have hsB:∀ t,b (single t)=false:=fun t=>(Bool.or_eq_false_iff.mp (hs t)).2
  have hpA:a (pair i j)=true:=by
    rcases Bool.or_eq_true_iff.mp hp with h | h
    · exact h
    · rw [a45 hb i j hiB,hsB j] at h
      contradiction
  refine ⟨?_,hpA⟩
  by_contra hjA
  rw [a26 ha i j hjA,hsA i] at hpA
  contradiction
theorem a29 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hc:a17 (A ∪ B) (fun x=>a x && b x))
    {i j:Fin n} (hi:i ∈ A) (hj:j ∈ B) :
    (a (pair i j) && b (pair i j))=true:=by
  obtain ⟨hsA,hsB⟩:=a21 hd ha hb hc
  have hiB:i ∉ B:=Finset.disjoint_left.mp hd hi
  have hjA:j ∉ A:=Finset.disjoint_right.mp hd hj
  rw [a26 ha i j hjA,a45 hb i j hiB,hsA i hi,hsB j hj]
  rfl
theorem a0 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (hb:RO B b)
    {i j:Fin n} (hi:i ∈ A) (hp:(a (pair i j) && b (pair i j))=true) :
    j ∈ B:=by
  by_contra hjB
  have hiB:i ∉ B:=Finset.disjoint_left.mp hd hi
  rw [a66 hb i j hiB hjB,Bool.and_false] at hp
  contradiction
def Matched (mate:Fin n → Fin n) (color:Fin n → Bool)
    (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  NoSingle f ∧
  (∀ i ∈ S,mate i ∈ S) ∧
  (∀ i ∈ S,f (pair i (mate i))=true) ∧
  (∀ i j,color i≠color j → j≠mate i → f (pair i j)=false)
theorem a23 {mate:Fin n → Fin n} {color:Fin n → Bool}
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool} (h:Matched mate color S f) :
    a17 S f:=fun i hi=>⟨mate i,h.2.1 i hi,h.2.2.1 i hi⟩
theorem a24 {mate:Fin n → Fin n} {color:Fin n → Bool}
    {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hm:Matched mate color (A ∪ B) (fun x=>a x || b x)) :
    Matched mate color A a:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact (Bool.or_eq_false_iff.mp (hm.1 i)).1
  · intro i hi
    exact (a4 hd ha hb hm.1 hi (hm.2.2.1 i (Finset.mem_union_left _ hi))).1
  · intro i hi
    exact (a4 hd ha hb hm.1 hi (hm.2.2.1 i (Finset.mem_union_left _ hi))).2
  · intro i j hc hj
    exact (Bool.or_eq_false_iff.mp (hm.2.2.2 i j hc hj)).1
theorem a35 {mate:Fin n → Fin n} {color:Fin n → Bool}
    {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hm:Matched mate color (A ∪ B) (fun x=>a x || b x)) :
    Matched mate color B b:=by
  have h:Matched mate color (B ∪ A) (fun x=>b x || a x):=by
    simpa only [Finset.union_comm,Bool.or_comm] using hm
  exact a24 hd.symm hb ha h
theorem a13 {mate:Fin n → Fin n} {color:Fin n → Bool}
    (hmi:Function.Involutive mate) (hcol:∀ i,color (mate i)≠color i)
    {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:RO A a) (hb:RO B b)
    (hm:Matched mate color (A ∪ B) (fun x=>a x && b x)) :
    ∀ i ∈ A,∀ j ∈ A,color i=color j → i=j:=by
  intro i hi j hj hij
  have hmj:mate j ∈ B:=a0 hd hb hj
    (hm.2.2.1 j (Finset.mem_union_left _ hj))
  have ht:(a (pair i (mate j)) && b (pair i (mate j)))=true :=
    a29 hd ha hb (a23 hm) hi hmj
  have hcm:color i≠color (mate j):=by
    intro h
    exact hcol j (h.symm.trans hij)
  have hmate:mate j=mate i:=by
    by_contra hne
    have hf:=hm.2.2.2 i (mate j) hcm hne
    dsimp only at hf
    rw [hf] at ht
    contradiction
  exact (hmi.injective hmate).symm
def a31 (color:Fin n → Bool) (S:Finset (Fin n))
    (f:(Fin n → Bool) → Bool):Prop :=
  ∀ i ∈ S,∀ j ∈ S,∀ l ∈ S,color i=color j → color i=color l →
    f (pair i j)=true → f (pair i l)=true → j=l
theorem a22 {mate:Fin n → Fin n} {color:Fin n → Bool}
    (hmi:Function.Involutive mate) (hcol:∀ i,color (mate i)≠color i)
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hm:Matched mate color S f):a31 color S f:=by
  let Q:=fun (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool) =>
    RO S f∧(Matched mate color S f → a31 color S f)
  have hQ:Q S f:=hf Q (by
    intro i
    refine ⟨a34 i,?_⟩
    intro hm
    have hs:=hm.1 i
    simp [single] at hs) (by
    intro A B a b hd ha hb
    constructor
    · refine ⟨ro_and hd ha.1 hb.1,?_⟩
      intro hm i hi j hj l hl hij hil hpj hpl
      have hinjA:=a13 hmi hcol hd ha.1 hb.1 hm
      have hm':Matched mate color (B ∪ A) (fun x=>b x && a x):=by
        simpa only [Finset.union_comm,Bool.and_comm] using hm
      have hinjB:=a13 hmi hcol hd.symm hb.1 ha.1 hm'
      rcases Finset.mem_union.mp hi with hi | hi
      · have hjB:=a0 hd hb.1 hi hpj
        have hlB:=a0 hd hb.1 hi hpl
        exact hinjB j hjB l hlB (hij.symm.trans hil)
      · have hpj':(b (pair i j) && a (pair i j))=true:=by simpa only [Bool.and_comm] using hpj
        have hpl':(b (pair i l) && a (pair i l))=true:=by simpa only [Bool.and_comm] using hpl
        have hjA:=a0 hd.symm ha.1 hi hpj'
        have hlA:=a0 hd.symm ha.1 hi hpl'
        exact hinjA j hjA l hlA (hij.symm.trans hil)
    · refine ⟨ro_or hd ha.1 hb.1,?_⟩
      intro hm i hi j hj l hl hij hil hpj hpl
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨hjA,hpjA⟩:=a4 hd ha.1 hb.1 hm.1 hi hpj
        obtain ⟨hlA,hplA⟩:=a4 hd ha.1 hb.1 hm.1 hi hpl
        exact ha.2 (a24 hd ha.1 hb.1 hm) i hi j hjA l hlA hij hil hpjA hplA
      · have hm':Matched mate color (B ∪ A) (fun x=>b x || a x):=by
          simpa only [Finset.union_comm,Bool.or_comm] using hm
        have hpj':(b (pair i j) || a (pair i j))=true:=by simpa only [Bool.or_comm] using hpj
        have hpl':(b (pair i l) || a (pair i l))=true:=by simpa only [Bool.or_comm] using hpl
        obtain ⟨hjB,hpjB⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi hpj'
        obtain ⟨hlB,hplB⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi hpl'
        exact hb.2 (a35 hd ha.1 hb.1 hm) i hi j hjB l hlB hij hil hpjB hplB)
  exact hQ.2 hm
end L8.R017
namespace L8.R017
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {n:ℕ}
theorem a11 {mate:Fin n → Fin n} {color:Fin n → Bool}
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hm:Matched mate color S f) :
    ∀ i ∈ S,∀ j ∈ S,f (pair i j)=true → f (pair (mate i) (mate j))=true:=by
  let Q:=fun (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool) =>
    RO S f∧(Matched mate color S f →
      ∀ i ∈ S,∀ j ∈ S,f (pair i j)=true → f (pair (mate i) (mate j))=true)
  have hQ:Q S f:=hf Q (by
    intro i
    refine ⟨a34 i,?_⟩
    intro hm
    have hs:=hm.1 i
    simp [single] at hs) (by
    intro A B a b hd ha hb
    constructor
    · refine ⟨ro_and hd ha.1 hb.1,?_⟩
      intro hm i hi j hj hp
      have hm':Matched mate color (B ∪ A) (fun x=>b x && a x):=by
        simpa only [Finset.union_comm,Bool.and_comm] using hm
      rcases Finset.mem_union.mp hi with hi | hi
      · have hjB:=a0 hd hb.1 hi hp
        have hmiB:=a0 hd hb.1 hi (hm.2.2.1 i (Finset.mem_union_left _ hi))
        have hmjA:=a0 hd.symm ha.1 hjB
          (hm'.2.2.1 j (Finset.mem_union_left _ hjB))
        have h:=a29 hd.symm hb.1 ha.1 (a23 hm') hmiB hmjA
        simpa only [Bool.and_comm] using h
      · have hp':(b (pair i j) && a (pair i j))=true:=by
          simpa only [Bool.and_comm] using hp
        have hjA:=a0 hd.symm ha.1 hi hp'
        have hmiA:=a0 hd.symm ha.1 hi
          (hm'.2.2.1 i (Finset.mem_union_left _ hi))
        have hmjB:=a0 hd hb.1 hjA (hm.2.2.1 j (Finset.mem_union_left _ hjA))
        exact a29 hd ha.1 hb.1 (a23 hm) hmiA hmjB
    · refine ⟨ro_or hd ha.1 hb.1,?_⟩
      intro hm i hi j hj hp
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨hjA,hpA⟩:=a4 hd ha.1 hb.1 hm.1 hi hp
        have h:=ha.2 (a24 hd ha.1 hb.1 hm) i hi j hjA hpA
        dsimp only
        rw [h,Bool.true_or]
      · have hm':Matched mate color (B ∪ A) (fun x=>b x || a x):=by
          simpa only [Finset.union_comm,Bool.or_comm] using hm
        have hp':(b (pair i j) || a (pair i j))=true:=by
          simpa only [Bool.or_comm] using hp
        obtain ⟨hjB,hpB⟩:=a4 hd.symm hb.1 ha.1 hm'.1 hi hp'
        have h:=hb.2 (a35 hd ha.1 hb.1 hm) i hi j hjB hpB
        dsimp only
        rw [h,Bool.or_true])
  exact hQ.2 hm
end L8.R017
namespace L8.R017
variable {α : Type*}
theorem a44 (R : α → α → Prop)
    (hs:∀ {a b},R a b → R b a) (hi:∀ a,¬ R a a)
    (hu:∀ a b c,R a b → R a c → b=c) :
    ∃ p:Equiv.Perm α,Function.Involutive p ∧
      (∀ a b,R a b↔p a=b∧b≠a) ∧
      (∀ q:Equiv.Perm α,(∀ a b,R a b↔q a=b∧b≠a) → q=p):=by
  classical
  let p : α → α := fun a=>if h:∃ b,R a b then Classical.choose h else a
  have hpR:∀ a b,R a b → p a=b:=by
    intro a b h
    have he:∃ b,R a b:=⟨b,h⟩
    dsimp only [p]
    rw [dite_eq_left he]
    exact hu a _ b (Classical.choose_spec he) h
  have hp:∀ a,p a=a∨R a (p a):=by
    intro a
    by_cases he:∃ b,R a b
    · right
      dsimp only [p]
      rw [dite_eq_left he]
      exact Classical.choose_spec he
    · left
      simp [p,he]
  have hpi:Function.Involutive p:=by
    intro a
    rcases hp a with h | h
    · rw [h,h]
    · exact hpR _ _ (hs h)
  let e:Equiv.Perm α := hpi.toPerm p
  have heval:∀ a,e a=p a:=fun _=>rfl
  have hiff:∀ a b,R a b↔e a=b∧b≠a:=by
    intro a b
    constructor
    · intro h
      refine ⟨hpR a b h,?_⟩
      intro hab
      exact hi a (hab ▸ h)
    · rintro ⟨hab,hn⟩
      rcases hp a with h | h
      · exact False.elim (hn (hab.symm.trans h))
      · exact hab ▸ h
  refine ⟨e,hpi,hiff,?_⟩
  intro q hq
  apply Equiv.ext
  intro a
  by_cases h:p a=a
  · by_cases hqa:q a=a
    · exact hqa.trans h.symm
    · have hr:=(hq a (q a)).2 ⟨rfl,hqa⟩
      have he:=hpR a (q a) hr
      exact False.elim (hqa (he.symm.trans h))
  · have hr:=(hiff a (e a)).2 ⟨rfl,h⟩
    exact (hq a (e a)).1 hr |>.1
theorem a19 {R : α → α → Prop} {p:Equiv.Perm α}
    (hp:∀ a b,R a b↔p a=b∧b≠a)
    (σ : α → α) (hσ : Function.Involutive σ)
    (hR:∀ a b,R a b → R (σ a) (σ b)) :
    ∀ a,p (σ a) = σ (p a):=by
  intro a
  by_cases he:p a=a
  · by_cases he':p (σ a) = σ a
    · rw [he,he']
    · have h:=hR (σ a) (p (σ a)) ((hp _ _).2 ⟨rfl,he'⟩)
      rw [hσ a] at h
      obtain ⟨hpa,hne⟩:=(hp _ _).1 h
      exact False.elim (hne (hpa.symm.trans he))
  · have h:=hR a (p a) ((hp _ _).2 ⟨rfl,he⟩)
    exact ((hp _ _).1 h).1
end L8.R017
namespace L8.R017
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {n:ℕ}
theorem a48:∀ a b c d:Bool,a≠c → b≠d → c=d → a=b:=by decide
theorem matched_involution_normal_form {mate:Fin n → Fin n} {color:Fin n → Bool}
    (hmi:Function.Involutive mate) (hcol:∀ i,color (mate i)≠color i)
    {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (hf:RO S f) (hm:Matched mate color S f) :
    ∃ p:Equiv.Perm (Fin n),Function.Involutive p ∧
      (∀ i,color (p i)=color i) ∧
      (∀ i,p (mate i)=mate (p i)) ∧
      (∀ i,i ∉ S → p i=i) ∧
      (∀ x,f x=true↔∃ i ∈ S,
        (x i=true∧x (mate i)=true) ∨
        (p i≠i∧x i=true∧x (p i)=true)) ∧
      (∀ i j,(i ∈ S∧j ∈ S∧color i=color j∧f (pair i j)=true) ↔
        p i=j∧j≠i):=by
  classical
  let R:Fin n → Fin n → Prop:=fun i j =>
    i ∈ S∧j ∈ S∧color i=color j∧f (pair i j)=true
  have hsym:∀ {i j},R i j → R j i:=by
    intro i j h
    refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
    rw [a54]
    exact h.2.2.2
  have hirr:∀ i,¬ R i i:=by
    intro i h
    have hp:pair i i=single i:=by funext j;simp [pair,single]
    have htrue:=h.2.2.2
    rw [hp,hm.1 i] at htrue
    contradiction
  have hunique:∀ i j l,R i j → R i l → j=l:=by
    intro i j l h1 h2
    exact a22 hmi hcol hf hm i h1.1 j h1.2.1 l h2.2.1
      h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2
  obtain ⟨p,hpi,hp,hpu⟩:=a44 R hsym hirr hunique
  have hcolor:∀ i,color (p i)=color i:=by
    intro i
    by_cases he:p i=i
    · rw [he]
    · exact ((hp i (p i)).2 ⟨rfl,he⟩).2.2.1.symm
  have hmirror:∀ i j,R i j → R (mate i) (mate j):=by
    intro i j h
    refine ⟨hm.2.1 i h.1,hm.2.1 j h.2.1,?_,?_⟩
    · exact a48 _ _ _ _ (hcol i) (hcol j) h.2.2.1
    · exact a11 hf hm i h.1 j h.2.1 h.2.2.2
  have hcomm:=a19 hp mate hmi hmirror
  have hout:∀ i,i ∉ S → p i=i:=by
    intro i hi
    by_contra he
    exact hi ((hp i (p i)).2 ⟨rfl,he⟩).1
  refine ⟨p,hpi,hcolor,hcomm,hout,?_,hp⟩
  intro x
  constructor
  · intro hfx
    obtain ⟨i,hi,j,hj,hpair,hxi,hxj⟩ :=
      (a43 hf hm.1 (a23 hm) x).1 hfx
    by_cases hc:color i=color j
    · have hrij:R i j:=⟨hi,hj,hc,hpair⟩
      obtain ⟨hpij,hji⟩:=(hp i j).1 hrij
      refine ⟨i,hi,Or.inr ⟨?_,hxi,?_⟩⟩
      · simpa only [hpij] using hji
      · simpa only [hpij] using hxj
    · have hjm:j=mate i:=by
        by_contra hne
        have hz:=hm.2.2.2 i j hc hne
        rw [hz] at hpair
        contradiction
      exact ⟨i,hi,Or.inl ⟨hxi,hjm ▸ hxj⟩⟩
  · rintro ⟨i,hi,h | h⟩
    · exact a63 hf _ _ (a75 h.1 h.2) (hm.2.2.1 i hi)
    · have hr:=(hp i (p i)).2 ⟨rfl,h.1⟩
      exact a63 hf _ _ (a75 h.2.1 h.2.2) hr.2.2.2
end L8.R017
namespace L8.R017.RowColumn
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {k:ℕ}
abbrev row (i:Fin k):Fin (k+k):=Fin.castAdd k i
abbrev col (i:Fin k):Fin (k+k):=Fin.natAdd k i
def mate:Fin (k+k) → Fin (k+k):=Fin.append col row
def color:Fin (k+k) → Bool:=Fin.append (fun _=>false) (fun _=>true)
@[simp] theorem mate_row (i:Fin k):mate (row i)=col i:=Fin.append_left _ _ i
@[simp] theorem mate_col (i:Fin k):mate (col i)=row i:=Fin.append_right _ _ i
@[simp] theorem color_row (i:Fin k):color (row i)=false:=Fin.append_left _ _ i
@[simp] theorem color_col (i:Fin k):color (col i)=true:=Fin.append_right _ _ i
theorem a61:Function.Involutive (mate (k:=k)):=by
  intro i
  induction i using Fin.addCases with
  | left j=>exact (congrArg mate (mate_row j)).trans (mate_col j)
  | right j=>exact (congrArg mate (mate_col j)).trans (mate_row j)
theorem a86 (i:Fin (k+k)):color (mate i)≠color i:=by
  induction i using Fin.addCases with
  | left j=>change color (mate (row j))≠color (row j);rw [mate_row,color_col,color_row];decide
  | right j=>change color (mate (col j))≠color (col j);rw [mate_col,color_row,color_col];decide
theorem a10:Function.Injective (row (k:=k)):=Fin.castAdd_injective k k
theorem a14:Function.Injective (col (k:=k)):=Fin.natAdd_injective k k
@[simp] theorem row_eq_iff (i j:Fin k):row i=row j↔i=j:=a10.eq_iff
@[simp] theorem col_eq_iff (i j:Fin k):col i=col j↔i=j:=a14.eq_iff
theorem a92 (p:Equiv.Perm (Fin (k+k)))
    (hc:∀ i,color (p i)=color i) (i:Fin k):∃ j,p (row i)=row j:=by
  have hcolor:=hc (row i)
  generalize he:p (row i)=v at *
  induction v using Fin.addCases with
  | left j=>exact ⟨j,rfl⟩
  | right j =>
    rw [color_row] at hcolor
    change color (col j)=false at hcolor
    rw [color_col] at hcolor
    contradiction
def a5 (p:Equiv.Perm (Fin k)) (x y:Fin k → Bool):Bool :=
  decide (∃ i:Fin k,
    (x i=true∧y i=true) ∨
    (p i≠i∧((x i=true∧x (p i)=true) ∨
      (y i=true∧y (p i)=true))))
theorem a32 (f:(Fin (k+k) → Bool) → Bool)
    (hf:RO Finset.univ f) (hm:L8.R017.Matched mate color Finset.univ f) :
    ∃ p:Equiv.Perm (Fin k),Function.Involutive p ∧
      ∀ x y,f (Fin.append x y)=a5 p x y:=by
  classical
  obtain ⟨p,hpi,hcol,hcomm,hout,hfn,hedge⟩ :=
    L8.R017.matched_involution_normal_form a61 a86 hf hm
  choose q hq using a92 p hcol
  have hqi:Function.Involutive q:=by
    intro i
    apply a10
    rw [← hq (q i),← hq i,hpi (row i)]
  let e:Equiv.Perm (Fin k):=hqi.toPerm q
  have hp_row:∀ i,p (row i)=row (e i):=hq
  have hp_col:∀ i,p (col i)=col (e i):=by
    intro i
    rw [← mate_row i,hcomm,hp_row,mate_row]
  have hnrow:∀ i,p (row i)≠row i↔e i≠i:=by
    intro i
    rw [hp_row]
    exact not_congr (a10.eq_iff)
  have hncol:∀ i,p (col i)≠col i↔e i≠i:=by
    intro i
    rw [hp_col]
    exact not_congr (a14.eq_iff)
  refine ⟨e,hqi,?_⟩
  intro x y
  apply Bool.eq_iff_iff.mpr
  rw [hfn]
  simp only [a5,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,h⟩
    induction v using Fin.addCases with
    | left i =>
      rcases h with h | ⟨hn,h1,h2⟩
      · refine ⟨i,Or.inl ?_⟩
        simpa only [mate_row,Fin.append_left,Fin.append_right] using h
      · refine ⟨i,Or.inr ⟨(hnrow i).mp hn,Or.inl ⟨?_,?_⟩⟩⟩
        · simpa only [Fin.append_left] using h1
        · simpa only [hp_row,Fin.append_left] using h2
    | right i =>
      rcases h with h | ⟨hn,h1,h2⟩
      · refine ⟨i,Or.inl ?_⟩
        simpa only [mate_col,Fin.append_left,Fin.append_right] using h.symm
      · refine ⟨i,Or.inr ⟨(hncol i).mp hn,Or.inr ⟨?_,?_⟩⟩⟩
        · simpa only [Fin.append_right] using h1
        · simpa only [hp_col,Fin.append_right] using h2
  · rintro ⟨i,h | ⟨hn,h | h⟩⟩
    · refine ⟨row i,Finset.mem_univ _,Or.inl ?_⟩
      simpa only [mate_row,Fin.append_left,Fin.append_right] using h
    · refine ⟨row i,Finset.mem_univ _,Or.inr ⟨(hnrow i).mpr hn,?_,?_⟩⟩
      · simpa only [Fin.append_left] using h.1
      · simpa only [hp_row,Fin.append_left] using h.2
    · refine ⟨col i,Finset.mem_univ _,Or.inr ⟨(hncol i).mpr hn,?_,?_⟩⟩
      · simpa only [Fin.append_right] using h.1
      · simpa only [hp_col,Fin.append_right] using h.2
theorem a16 (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p)
    (i j:Fin k) :
    a5 p (pair i j) (fun _=>false)=true↔p i=j∧j≠i:=by
  simp only [a5,decide_eq_true_eq,Bool.false_eq_true,and_false,or_false,false_or,
    pair]
  constructor
  · rintro ⟨a,hn,ha,hpa⟩
    have ha':a=i∨a=j:=by simpa using ha
    have hpa':p a=i∨p a=j:=by simpa using hpa
    rcases ha' with hai | haj
    · subst a
      rcases hpa' with h | h
      · exact False.elim (hn h)
      · exact ⟨h,fun hji=>hn (h.trans hji)⟩
    · subst a
      rcases hpa' with h | h
      · have hij:p i=j:=by rw [← h,hp j]
        exact ⟨hij,fun hji=>hn (h.trans hji.symm)⟩
      · exact False.elim (hn h)
  · rintro ⟨hij,hji⟩
    refine ⟨i,?_,?_,?_⟩
    · exact fun h=>hji (hij.symm.trans h)
    · simp
    · simp [hij]
theorem a38 (p q:Equiv.Perm (Fin k))
    (hp:Function.Involutive p) (hq:Function.Involutive q)
    (he:∀ x y,a5 p x y=a5 q x y):p=q:=by
  have hr:∀ i j,(p i=j∧j≠i)↔(q i=j∧j≠i):=by
    intro i j
    rw [← a16 p hp i j,← a16 q hq i j,he]
  apply Equiv.ext
  intro i
  by_cases hn:p i=i
  · by_cases hnq:q i=i
    · exact hn.trans hnq.symm
    · have h:=(hr i (q i)).2 ⟨rfl,hnq⟩
      exact False.elim (hnq (h.1.symm.trans hn))
  · exact ((hr i (p i)).1 ⟨rfl,hn⟩).1.symm
theorem a15 (f:(Fin (k+k) → Bool) → Bool)
    (hf:RO Finset.univ f) (hm:L8.R017.Matched mate color Finset.univ f) :
    ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
      ∀ x y,f (Fin.append x y)=a5 p x y:=by
  obtain ⟨p,hp,he⟩:=a32 f hf hm
  refine ⟨p,⟨hp,he⟩,?_⟩
  intro q hq
  apply a38 q p hq.1 hp
  intro x y
  exact (hq.2 x y).symm.trans (he x y)
end L8.R017.RowColumn
namespace L8.R017.RowColumn
open L8.R012.TightReadOnce L8.R012.ReadOncePath
variable {k:ℕ}
theorem a55 (hk:2 ≤ k) (i:Fin k):∃ j:Fin k,j≠i:=by
  let z:Fin k:=⟨0,by omega⟩
  let o:Fin k:=⟨1,by omega⟩
  by_cases hi:i=z
  · refine ⟨o,?_⟩
    intro h
    have hv:=congrArg Fin.val (h.trans hi)
    change 1=0 at hv
    omega
  · exact ⟨z,Ne.symm hi⟩
theorem a36 (hk:2 ≤ k) (f:(Fin (k+k) → Bool) → Bool)
    (hmono:∀ x y,(∀ i,x i=true → y i=true) → f x=true → f y=true)
    (hrep:∀ i j:Fin k,f (pair (row i) (col j))=decide (i=j)) :
    L8.R017.Matched mate color Finset.univ f:=by
  have hs:L8.R017.NoSingle f:=by
    intro v
    apply Bool.eq_false_iff.mpr
    intro htrue
    induction v using Fin.addCases with
    | left i =>
      obtain ⟨j,hji⟩:=a55 hk i
      have hx:=hmono (single (row i)) (pair (row i) (col j)) (by
        intro t ht
        have he:t=row i:=by simpa [single] using ht
        simp [pair,he]) htrue
      rw [hrep,decide_eq_false (Ne.symm hji)] at hx
      contradiction
    | right i =>
      obtain ⟨j,hji⟩:=a55 hk i
      have hx:=hmono (single (col i)) (pair (row j) (col i)) (by
        intro t ht
        have he:t=col i:=by simpa [single] using ht
        simp [pair,he]) htrue
      rw [hrep,decide_eq_false hji] at hx
      contradiction
  refine ⟨hs,by simp,?_,?_⟩
  · intro v hv
    induction v using Fin.addCases with
    | left i =>
      change f (pair (row i) (mate (row i)))=true
      rw [mate_row,hrep]
      simp
    | right i =>
      change f (pair (col i) (mate (col i)))=true
      rw [mate_col,a54,hrep]
      simp
  · intro v w hc hne
    induction v using Fin.addCases with
    | left i =>
      induction w using Fin.addCases with
      | left j=>exact False.elim (hc ((color_row i).trans (color_row j).symm))
      | right j =>
        change col j≠mate (row i) at hne
        rw [mate_row] at hne
        have hij:i≠j:=fun h=>hne (congrArg col h.symm)
        rw [hrep,decide_eq_false hij]
    | right i =>
      induction w using Fin.addCases with
      | left j =>
        change row j≠mate (col i) at hne
        rw [mate_col] at hne
        have hji:j≠i:=fun h=>hne (congrArg row h)
        rw [a54,hrep,decide_eq_false hji]
      | right j=>exact False.elim (hc ((color_col i).trans (color_col j).symm))
theorem a25 (hk:2 ≤ k) (f:(Fin (k+k) → Bool) → Bool)
    (hf:RO Finset.univ f)
    (hrep:∀ i j:Fin k,f (pair (row i) (col j))=decide (i=j)) :
    ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
      ∀ x y,f (Fin.append x y)=a5 p x y:=by
  exact a15 f hf (a36 hk f (a63 hf) hrep)
end L8.R017.RowColumn
namespace L8.R017.CircuitForward
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open L8.R012.TightReadOnce L8.R012.ReadOncePath
open L8.R017.RowColumn
theorem a67 (g:Gate) (hg:g.op=GateOp.and∨g.op=GateOp.or)
    (w w':List Bool)
    (h:∀ i ∈ g.inputs,w.getD i false=true → w'.getD i false=true)
    (he:g.op.eval (g.inputs.map fun i=>w.getD i false)=true) :
    g.op.eval (g.inputs.map fun i=>w'.getD i false)=true:=by
  rcases hg with hg | hg <;> rw [hg] at he ⊢ <;> simp [GateOp.eval] at he ⊢
  · intro i hi
    exact h i hi (he i hi)
  · obtain ⟨i,hi,hv⟩:=he
    exact ⟨i,hi,h i hi hv⟩
theorem a64 (gs:List Gate)
    (hm:∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or) :
    ∀ w w':List Bool,w.length=w'.length →
    (∀ i,w.getD i false=true → w'.getD i false=true) →
    ∀ i,(a3 gs w).getD i false=true → (a3 gs w').getD i false=true:=by
  induction gs with
  | nil=>intro w w' hl h;exact h
  | cons g gs ih =>
    intro w w' hl h i hi
    apply ih (fun g' hg'=>hm g' (List.mem_cons_of_mem _ hg'))
      (w++[g.op.eval (g.inputs.map fun a=>w.getD a false)])
      (w'++[g.op.eval (g.inputs.map fun a=>w'.getD a false)]) (by simp [hl]) ?_ i hi
    intro j hj
    by_cases he:j=w.length
    · rw [he,a7] at hj
      rw [he,hl,a7]
      exact a67 g (hm g List.mem_cons_self) w w' (fun a _=>h a) hj
    · rw [a8 _ _ _ _ he] at hj
      rw [a8 _ _ _ _ (by omega)]
      exact h j hj
theorem a74 {n:ℕ} (C:Circuit) (hm:Monotone2 C)
    (x y:Fin n → Bool) (h:∀ i,x i=true → y i=true)
    (he:C.eval (List.ofFn x)=true):C.eval (List.ofFn y)=true:=by
  apply a64 C.gates (fun g hg=>(hm g hg).1)
    (List.ofFn x) (List.ofFn y) (by simp) ?_ C.output he
  intro j hj
  by_cases hjn:j < n
  · have hx:x ⟨j,hjn⟩=true:=by simpa [hjn] using hj
    simpa [hjn] using h ⟨j,hjn⟩ hx
  · rw [List.getD_eq_default _ _ (by simp;omega)] at hj
    contradiction
theorem a30 {k:ℕ} (i j:Fin k) :
    List.ofFn (pair (row i) (col j))=oneEach i j:=by
  have h:pair (row i) (col j) =
      Fin.append (single i) (single j):=by
    funext v
    induction v using Fin.addCases with
    | left t =>
      have hne:row t≠col j:=by
        intro h
        have hval:=congrArg (fun z:Fin (k+k)=>z.val) h
        change t.val=k+j.val at hval
        omega
      simp only [pair,single,Fin.append_left]
      simp only [hne,or_false]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using a10.eq_iff)
    | right t =>
      have hne:col t≠row i:=by
        intro h
        have hval:=congrArg (fun z:Fin (k+k)=>z.val) h
        change k+t.val=i.val at hval
        omega
      simp only [pair,single,Fin.append_right]
      simp only [hne,false_or]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using a14.eq_iff)
  rw [h,List.ofFn_fin_append]
  rfl
theorem a49 {k:ℕ} (hk:2 ≤ k) (C:Circuit)
    (hm:Monotone2 C) (hsize:C.size+1 ≤ 2*k)
    (hrep:Represents (fun i j:Fin k=>decide (i=j)) C) :
    RO Finset.univ (fun x:Fin (k+k) → Bool=>C.eval (List.ofFn x)):=by
  let f:(Fin (k+k) → Bool) → Bool:=fun x=>C.eval (List.ofFn x)
  have hrep':∀ i j:Fin k,f (pair (row i) (col j))=decide (i=j):=by
    intro i j
    exact (congrArg C.eval (a30 i j)).trans (hrep i j)
  have hm':=a36 hk f (a74 C hm) hrep'
  have hsens:∀ i ∈ (Finset.univ:Finset (Fin (k+k))),
      ∃ x y:Fin (k+k) → Bool,(∀ j,j≠i → x j=y j) ∧
        (C.wires (List.ofFn x)).getD C.output false ≠
          (C.wires (List.ofFn y)).getD C.output false:=by
    intro i hi
    refine ⟨pair i (mate i),single (mate i),?_,?_⟩
    · intro j hji
      simp [pair,single,hji]
    · change f (pair i (mate i))≠f (single (mate i))
      rw [hm'.2.2.1 i hi,hm'.1 (mate i)]
      decide
  have hvalid:C.output < (k+k)+C.gates.length:=by
    let z:Fin k:=⟨0,by omega⟩
    have ht:=hrep' z z
    have ht':(C.wires (List.ofFn (pair (row z) (col z)))).getD C.output false=true:=by
      change f (pair (row z) (col z))=true
      simpa only [decide_true] using ht
    by_contra hn
    have hl:(C.wires (List.ofFn (pair (row z) (col z)))).length=(k+k)+C.gates.length:=by
      rw [a91,a12]
      simp
    rw [List.getD_eq_default _ _ (by omega)] at ht'
    contradiction
  have hb:=a41 C (k+k) C.gates.length C.output le_rfl hvalid
    (fun g hg=>(hm g hg).2) Finset.univ hsens
  have hcard:(Finset.univ:Finset (Fin (k+k))).card=C.gates.length+1:=by
    simp only [Finset.card_univ,Fintype.card_fin] at hb ⊢
    change C.gates.length+1 ≤ 2*k at hsize
    omega
  exact a65 C (k+k) C.gates.length C.output le_rfl hvalid
    (fun g hg=>⟨by have h:=(hm g hg).1;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h;tauto,(hm g hg).2⟩)
    Finset.univ hcard hsens
theorem equality_circuit_classification {k:ℕ} (hk:2 ≤ k) (C:Circuit)
    (hm:Monotone2 C) (hsize:C.size+1 ≤ 2*k)
    (hrep:Represents (fun i j:Fin k=>decide (i=j)) C) :
    ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
      ∀ x y,C.eval (List.ofFn x++List.ofFn y)=a5 p x y:=by
  have h:=a25 hk
    (fun x:Fin (k+k) → Bool=>C.eval (List.ofFn x))
    (a49 hk C hm hsize hrep) (by
      intro i j
      rw [a30]
      exact hrep i j)
  simpa only [List.ofFn_fin_append] using h
end L8.R017.CircuitForward
namespace L8.R017
 theorem official_forward:∀ (k:Nat),2 ≤ k → ∀ f:(Fin k → Bool) → (Fin k → Bool) → Bool,
  (∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C∧C.size+1 ≤ 2*k ∧
    PEqualNP.Represents.Represents (fun i j:Fin k=>decide (i=j)) C ∧
    ∀ x y,f x y=C.eval (List.ofFn x++List.ofFn y)) →
  ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
    ∀ x y,f x y=decide (∃ i:Fin k,
        (x i=true∧y i=true) ∨
        (p i≠i∧((x i=true∧x (p i)=true) ∨
          (y i=true∧y (p i)=true)))):=by
  intro k hk f h
  obtain ⟨C,hm,hs,hr,he⟩:=h
  obtain ⟨p,hp,hu⟩:=CircuitForward.equality_circuit_classification hk C hm hs hr
  refine ⟨p,⟨hp.1,?_⟩,?_⟩
  · intro x y
    exact (he x y).trans (hp.2 x y)
  · intro q hq
    apply hu q
    refine ⟨hq.1,?_⟩
    intro x y
    exact (he x y).symm.trans (hq.2 x y)
end L8.R017
namespace L8.R020.ROCompiler
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L8.R012.TightReadOnce
variable {n:ℕ}
def GateOK (g:Gate):Prop :=
  (g.op=GateOp.and∨g.op=GateOp.or)∧g.inputs.length ≤ 2
def a50 (S:Finset (Fin n)) (f:(Fin n → Bool) → Bool):Prop :=
  ∀ m:ℕ,n ≤ m → ∃ (gs:List Gate) (out:ℕ),
    (∀ g ∈ gs,GateOK g)∧gs.length+1=S.card∧out < m+gs.length ∧
    ∀ w:List Bool,w.length=m →
      (a3 gs w).getD out false=f (fun i:Fin n=>w.getD i.val false)
theorem a69 (i:Fin n):a50 {i} (fun x=>x i):=by
  intro m hm
  refine ⟨[],i.val,?_,by simp,?_,?_⟩
  · simp
  · have:=i.isLt
    simp only [List.length_nil,Nat.add_zero]
    omega
  · intro w hw
    rfl
theorem a52 {A B:Finset (Fin n)} {a b:(Fin n → Bool) → Bool}
    (hd:Disjoint A B) (ha:a50 A a) (hb:a50 B b)
    (op:GateOp) (hop:op=GateOp.and∨op=GateOp.or) :
    a50 (A ∪ B) (fun x=>op.eval [a x,b x]):=by
  intro m hm
  obtain ⟨ga,oa,oka,lena,ra,eva⟩:=ha m hm
  obtain ⟨gb,ob,okb,lenb,rb,evb⟩:=hb (m+ga.length) (by omega)
  let M:=m+ga.length+gb.length
  refine ⟨ga++gb++[⟨op,[oa,ob]⟩],M,?_,?_,?_,?_⟩
  · intro g hg
    simp only [List.mem_append,List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact oka g hg
    · exact okb g hg
    · subst g
      exact ⟨hop,by simp⟩
  · rw [Finset.card_union_of_disjoint hd]
    simp only [List.length_append,List.length_singleton]
    omega
  · simp only [List.length_append,List.length_singleton]
    dsimp [M]
    omega
  · intro w hw
    rw [a18,a18]
    let wa:=a3 ga w
    let wb:=a3 gb wa
    have hwa:wa.length=m+ga.length:=by
      dsimp [wa]
      rw [a12,hw]
    have hwb:wb.length=M:=by
      dsimp [wb]
      rw [a12,hwa]
    have eqa:wb.getD oa false=a (fun i:Fin n=>w.getD i.val false):=by
      dsimp [wb]
      rw [a28 gb wa oa (by omega)]
      exact eva w hw
    have eqb:wb.getD ob false=b (fun i:Fin n=>w.getD i.val false):=by
      dsimp [wb]
      rw [evb wa hwa]
      congr 1
      funext i
      exact a28 ga w i.val (by have:=i.isLt;omega)
    change (a3 [⟨op,[oa,ob]⟩] wb).getD M false=_
    change (wb++[op.eval [wb.getD oa false,wb.getD ob false]]).getD M false=_
    rw [← hwb,a7,eqa,eqb]
theorem a77 {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (h:RO S f):a50 S f:=by
  apply h a50 a69
  intro A B a b hd ha hb
  constructor
  · simpa only [GateOp.eval,List.all_cons,List.all_nil,Bool.and_true,id_eq]
      using a52 hd ha hb GateOp.and (Or.inl rfl)
  · simpa only [GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,id_eq]
      using a52 hd ha hb GateOp.or (Or.inr rfl)
theorem a83 {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (h:RO S f) :
    ∃ C:Circuit,Monotone2 C∧C.size+1=S.card∧C.output < n+C.size ∧
      ∀ x:Fin n → Bool,C.eval (List.ofFn x)=f x:=by
  obtain ⟨gs,out,hok,hlen,hout,heval⟩:=a77 h n (le_refl n)
  refine ⟨⟨gs,out⟩,?_,hlen,hout,?_⟩
  · intro g hg
    obtain ⟨ho,hl⟩:=hok g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ho,hl⟩
  · intro x
    change (a3 gs (List.ofFn x)).getD out false=f x
    rw [heval (List.ofFn x) (by simp)]
    congr 1
    funext i
    simp
theorem ro_circuit_exists {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool}
    (h:RO S f) :
    ∃ C:Circuit,Monotone2 C∧C.size+1=S.card ∧
      ∀ x:Fin n → Bool,C.eval (List.ofFn x)=f x:=by
  obtain ⟨C,hC,hsize,_,heval⟩:=a83 h
  exact ⟨C,hC,hsize,heval⟩
end L8.R020.ROCompiler
namespace L8.R019.InvolutionRO
open L8.R012.TightReadOnce L8.R012.ReadOncePath L8.R017.RowColumn
variable {k:ℕ}
theorem a33 (i j:Fin k):row i≠col j:=by
  intro h
  have e:=congrArg (fun z:Fin (k+k)=>z.val) h
  change i.val=k+j.val at e
  omega
theorem a57 (i j:Fin k):col i≠row j:=(a33 j i).symm
def supp (S:Finset (Fin k)):Finset (Fin (k+k)):=S.image row ∪ S.image col
def clause (p:Equiv.Perm (Fin k)) (i:Fin k) (x:Fin (k+k) → Bool):Prop :=
  (x (row i)=true∧x (col i)=true) ∨
  (p i≠i∧((x (row i)=true∧x (row (p i))=true) ∨
    (x (col i)=true∧x (col (p i))=true)))
noncomputable def evalOn (p:Equiv.Perm (Fin k)) (S:Finset (Fin k))
    (x:Fin (k+k) → Bool):Bool:=by
  classical
  exact decide (∃ i ∈ S,clause p i x)
theorem a81 (S T:Finset (Fin k)):supp (S ∪ T)=supp S ∪ supp T:=by
  classical
  ext i
  simp only [supp,Finset.mem_union,Finset.mem_image]
  aesop
theorem a68 {S T:Finset (Fin k)} (hd:Disjoint S T) :
    Disjoint (supp S) (supp T):=by
  classical
  rw [Finset.disjoint_left] at hd ⊢
  intro v hv hw
  simp only [supp,Finset.mem_union,Finset.mem_image] at hv hw
  rcases hv with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rcases hw with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
    · exact hd hi ((a10 he) ▸ hj)
    · exact a57 j i he
  · rcases hw with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
    · exact a33 j i he
    · exact hd hi ((a14 he) ▸ hj)
theorem a73 (p:Equiv.Perm (Fin k)) (S T:Finset (Fin k)) :
    evalOn p (S ∪ T)=fun x=>evalOn p S x || evalOn p T x:=by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [evalOn,decide_eq_true_eq,Bool.or_eq_true,Finset.mem_union]
  aesop
theorem a85 (p:Equiv.Perm (Fin k)) (i:Fin k) (hi:p i=i) :
    RO (supp {i}) (evalOn p {i}):=by
  have hr:=ro_and (by simpa using a33 i i) (a34 (row i)) (a34 (col i))
  convert hr using 1
  · simp [supp]
  · funext x
    simp [evalOn,clause,hi]
theorem a90 (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p)
    (i j:Fin k) (hij:i≠j) (hpij:p i=j) :
    RO (supp {i,j}) (evalOn p {i,j}):=by
  have hpji:p j=i:=by rw [← hpij,hp i]
  have hA:=ro_or (by simpa using a33 i j) (a34 (row i)) (a34 (col j))
  have hB:=ro_or (by simpa using a57 i j) (a34 (col i)) (a34 (row j))
  have hd:Disjoint (({row i} ∪ {col j}):Finset (Fin (k+k))) ({col i} ∪ {row j}):=by
    rw [Finset.disjoint_left]
    intro v hv hw
    simp only [Finset.mem_union,Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl
    · rcases hw with he | he
      · exact a33 i i he
      · exact hij (a10 he)
    · rcases hw with he | he
      · exact hij.symm (a14 he)
      · exact a57 j j he
  have hr:=ro_and hd hA hB
  convert hr using 1
  · ext v
    simp only [supp,Finset.image_insert,Finset.image_singleton,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton]
    tauto
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [evalOn,decide_eq_true_eq,Finset.mem_insert,Finset.mem_singleton,
      exists_eq_or_imp,exists_eq_left,clause,hpij,hpji,Bool.and_eq_true,Bool.or_eq_true]
    tauto
theorem a79 (p:Equiv.Perm (Fin k)) (S T:Finset (Fin k))
    (hd:Disjoint S T) (hS:RO (supp S) (evalOn p S)) (hT:RO (supp T) (evalOn p T)) :
    RO (supp (S ∪ T)) (evalOn p (S ∪ T)):=by
  rw [a81,a73]
  exact ro_or (a68 hd) hS hT
theorem a72 (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p)
    (S:Finset (Fin k)) (hS:∀ i ∈ S,p i ∈ S) (hne:S.Nonempty) :
    RO (supp S) (evalOn p S):=by
  classical
  revert hS hne
  refine Finset.strongInductionOn S ?_
  intro S ih hS hne
  obtain ⟨i,hi⟩:=hne
  by_cases hfix:p i=i
  · let T:=S.erase i
    have ht:T ⊂ S:=Finset.erase_ssubset hi
    have hclose:∀ j ∈ T,p j ∈ T:=by
      intro j hj
      have hjs:=Finset.mem_erase.mp hj
      apply Finset.mem_erase.mpr
      constructor
      · intro he
        apply hjs.1
        exact p.injective (he.trans hfix.symm)
      · exact hS j hjs.2
    have heq:S={i} ∪ T:=by simp [T,hi]
    by_cases hempty:T = ∅
    · rw [heq,hempty,Finset.union_empty]
      exact a85 p i hfix
    · rw [heq]
      apply a79 p {i} T
      · simp [T]
      · exact a85 p i hfix
      · exact ih T ht hclose (Finset.nonempty_iff_ne_empty.mpr hempty)
  · let j:=p i
    have hij:i≠j:=Ne.symm hfix
    have hj:j ∈ S:=hS i hi
    have hpji:p j=i:=hp i
    let T:=(S.erase i).erase j
    have ht:T ⊂ S :=
      lt_of_le_of_lt (Finset.erase_subset j (S.erase i)) (Finset.erase_ssubset hi)
    have hclose:∀ a ∈ T,p a ∈ T:=by
      intro a ha
      have h:=Finset.mem_erase.mp ha
      have h':=Finset.mem_erase.mp h.2
      apply Finset.mem_erase.mpr
      constructor
      · intro he
        exact h'.1 (p.injective he)
      · apply Finset.mem_erase.mpr
        constructor
        · intro he
          exact h.1 (p.injective (he.trans hpji.symm))
        · exact hS a h'.2
    have heq:S={i,j} ∪ T:=by
      ext a
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_erase]
      constructor
      · intro ha
        by_cases hai:a=i
        · exact Or.inl (Or.inl hai)
        · by_cases haj:a=j
          · exact Or.inl (Or.inr haj)
          · exact Or.inr ⟨haj,hai,ha⟩
      · rintro ((rfl | rfl) | ⟨-,-,ha⟩)
        · exact hi
        · exact hj
        · exact ha
    by_cases hempty:T = ∅
    · rw [heq,hempty,Finset.union_empty]
      exact a90 p hp i j hij rfl
    · rw [heq]
      apply a79 p {i,j} T
      · simp [T,Finset.disjoint_left]
      · exact a90 p hp i j hij rfl
      · exact ih T ht hclose (Finset.nonempty_iff_ne_empty.mpr hempty)
theorem involution_ro (hk:0 < k) (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p) :
    RO Finset.univ (fun x:Fin (k+k) → Bool=>a5 p (fun i=>x (row i))
      (fun i=>x (col i))):=by
  have h:=a72 p hp Finset.univ (by simp) ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have hs:supp (Finset.univ:Finset (Fin k))=Finset.univ:=by
    ext v
    simp only [Finset.mem_univ,iff_true]
    induction v using Fin.addCases with
    | left i=>exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    | right i=>exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [hs] at h
  have he:evalOn p Finset.univ=(fun x:Fin (k+k) → Bool=>a5 p (fun i=>x (row i)) (fun i=>x (col i))):=by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [evalOn,clause,a5]
  rw [he] at h
  exact h
end L8.R019.InvolutionRO
namespace L8.R019.InverseBridge
open L8.R017.RowColumn L8.R012.TightReadOnce L8.R012.ReadOncePath
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
theorem a46 {k:ℕ} (p:Equiv.Perm (Fin k)) (i j:Fin k) :
    a5 p (single i) (single j)=decide (i=j):=by
  apply Bool.eq_iff_iff.mpr
  simp only [a5,single,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨hai,haj⟩ | ⟨hne,h | h⟩⟩
    · exact hai.symm.trans haj
    · exact False.elim (hne (h.2.trans h.1.symm))
    · exact False.elim (hne (h.2.trans h.1.symm))
  · intro hij
    exact ⟨i,Or.inl ⟨rfl,hij⟩⟩
theorem involution_circuit_of_compiler
    (compileRO:∀ {n:ℕ} {S:Finset (Fin n)} {f:(Fin n → Bool) → Bool},
      RO S f → ∃ C:Circuit,Monotone2 C∧C.size+1=S.card ∧
        ∀ x,C.eval (List.ofFn x)=f x)
    {k:ℕ} (hk:0 < k) (p:Equiv.Perm (Fin k)) (hp:Function.Involutive p) :
    ∃ C:Circuit,Monotone2 C∧C.size+1 ≤ 2*k ∧
      Represents (fun i j:Fin k=>decide (i=j)) C ∧
      ∀ x y,C.eval (List.ofFn x++List.ofFn y)=a5 p x y:=by
  obtain ⟨C,hm,hs,he⟩:=compileRO (InvolutionRO.involution_ro hk p hp)
  have hfull:∀ x y,C.eval (List.ofFn x++List.ofFn y)=a5 p x y:=by
    intro x y
    simpa only [List.ofFn_fin_append,Fin.append_left,Fin.append_right]
      using he (Fin.append x y)
  refine ⟨C,hm,?_,?_,hfull⟩
  · simp only [Finset.card_univ,Fintype.card_fin] at hs
    omega
  · intro i j
    change C.eval (List.ofFn (single i)++List.ofFn (single j))=decide (i=j)
    rw [hfull,a46]
end L8.R019.InverseBridge
namespace L8.R019
theorem official_full:∀ (k:Nat),2 ≤ k → ∀ f:(Fin k → Bool) → (Fin k → Bool) → Bool,
  (∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C∧C.size+1 ≤ 2*k ∧
    PEqualNP.Represents.Represents (fun i j:Fin k=>decide (i=j)) C ∧
    ∀ x y,f x y=C.eval (List.ofFn x++List.ofFn y)) ↔
  ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
    ∀ x y,f x y=decide (∃ i:Fin k,
        (x i=true∧y i=true) ∨
        (p i≠i∧((x i=true∧x (p i)=true) ∨
          (y i=true∧y (p i)=true)))):=by
  intro k hk f
  constructor
  · exact L8.R017.official_forward k hk f
  · rintro ⟨p,⟨hp,hf⟩,hu⟩
    obtain ⟨C,hm,hs,hr,he⟩:=InverseBridge.involution_circuit_of_compiler
      (fun h=>L8.R020.ROCompiler.ro_circuit_exists h) (by omega:0 < k) p hp
    refine ⟨C,hm,hs,hr,?_⟩
    intro x y
    exact (hf x y).trans (he x y).symm
end L8.R019
theorem L8_thm :
∀ (k:Nat),2 ≤ k → ∀ f:(Fin k → Bool) → (Fin k → Bool) → Bool,
  (∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C∧C.size+1 ≤ 2*k ∧
    PEqualNP.Represents.Represents (fun i j:Fin k=>decide (i=j)) C ∧
    ∀ x y,f x y=C.eval (List.ofFn x++List.ofFn y)) ↔
  ∃! p:Equiv.Perm (Fin k),Function.Involutive p ∧
    ∀ x y,f x y=decide (∃ i:Fin k,
        (x i=true∧y i=true) ∨
        (p i≠i∧((x i=true∧x (p i)=true) ∨
          (y i=true∧y (p i)=true)))):=L8.R019.official_full
end
end PEqualNP.Outside.L_meta_32581_aux.Circuits

namespace PEqualNP.Outside.L_meta_32581_aux.Core

def pairEnds {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1,e.2}

def edgesOf {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ p e.1 = e.2)

def binaryEval {n : ℕ} (p : Equiv.Perm (Fin n))
    (x y : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, (x i = true ∧ y i = true) ∨
    (p i ≠ i ∧ ((x i = true ∧ x (p i) = true) ∨ (y i = true ∧ y (p i) = true))))

theorem edge_in_row {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p)
    (R : Finset (Fin n)) :
    (∃ i, p i ≠ i ∧ i ∈ R ∧ p i ∈ R) ↔ ∃ e ∈ edgesOf p, pairEnds e ⊆ R := by
  constructor
  · rintro ⟨i, hn, hi, hj⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨(p i,i), by simp [edgesOf, h, hp i],
        by simpa only [pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hj hi⟩
    · exact ⟨(i,p i), by simp [edgesOf, h],
        by simpa only [pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj⟩
  · rintro ⟨⟨i,j⟩, he, inside⟩
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff] at inside
    exact ⟨i, he.2 ▸ he.1.ne.symm, inside.1, he.2 ▸ inside.2⟩

theorem eval_rows {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p)
    (R S : Finset (Fin n)) :
    binaryEval p (fun i => decide (i ∈ R)) (fun i => decide (i ∈ S)) = true ↔
      ¬Disjoint R S ∨ (∃ e ∈ edgesOf p, pairEnds e ⊆ R) ∨
        ∃ e ∈ edgesOf p, pairEnds e ⊆ S := by
  simp only [binaryEval, decide_eq_true_eq, Finset.not_disjoint_iff,
    ← edge_in_row _ hp, and_or_left, ← or_assoc, exists_or]

theorem pair_probe {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p)
    (e : Fin n × Fin n) (lt : e.1 < e.2) :
    binaryEval p (fun i => decide (i ∈ pairEnds e)) (fun _ => false) = true ↔
      e ∈ edgesOf p := by
  rw [show (fun _ : Fin n => false) = (fun i => decide (i ∈ (∅ : Finset (Fin n)))) by simp,
    eval_rows p hp]
  simp only [Finset.disjoint_empty_right, not_true_eq_false, false_or]
  constructor
  · rintro (⟨⟨i,j⟩, h, sub⟩ | ⟨⟨i,j⟩, _, sub⟩)
    · simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at h
      have hi := sub (show i ∈ pairEnds (i,j) by simp [pairEnds])
      have hj := sub (show j ∈ pairEnds (i,j) by simp [pairEnds])
      simp only [pairEnds, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases e with ⟨a,b⟩
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (lt_irrefl _ h.1).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · exact (not_lt_of_ge lt.le h.1).elim
      · exact (lt_irrefl _ h.1).elim
    · exact (Finset.notMem_empty i (sub (by simp [pairEnds]))).elim
  · exact fun h => Or.inl ⟨e,h,Finset.Subset.refl _⟩

theorem edgesOf_injective {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (hp : Function.Involutive p) (hq : Function.Involutive q)
    (eq : edgesOf p = edgesOf q) : p = q := by
  have moves {a b : Equiv.Perm (Fin n)}
      (ha : Function.Involutive a) (hb : Function.Involutive b)
      (eq : edgesOf a = edgesOf b) (i : Fin n) (hn : a i ≠ i) : a i = b i := by
    rcases lt_or_gt_of_ne hn with h | h
    · have mem : (a i,i) ∈ edgesOf a := by simp [edgesOf, h, ha i]
      rw [eq] at mem
      have app : b (a i) = i := (Finset.mem_filter.mp mem).2.2
      exact (hb (a i)).symm.trans (congrArg b app)
    · have mem : (i,a i) ∈ edgesOf a := by simp [edgesOf, h]
      rw [eq] at mem
      exact ((Finset.mem_filter.mp mem).2.2).symm
  apply Equiv.ext
  intro i
  by_cases h : p i = i
  · by_cases h' : q i = i
    · exact h.trans h'.symm
    · exact (moves hq hp eq.symm i h').symm
  · exact moves hp hq eq i h

theorem binaryEval_injective {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (hp : Function.Involutive p) (hq : Function.Involutive q)
    (eq : binaryEval p = binaryEval q) : p = q := by
  apply edgesOf_injective hp hq
  ext e
  by_cases lt : e.1 < e.2
  · rw [← pair_probe p hp e lt, ← pair_probe q hq e lt, eq]
  · simp [edgesOf, lt]

theorem negative_rows {n : ℕ} (p : Equiv.Perm (Fin n))
    (hp : Function.Involutive p) (neg : List (Finset (Fin n) × Finset (Fin n))) :
    (∀ z ∈ neg, binaryEval p (fun i => decide (i ∈ z.1)) (fun i => decide (i ∈ z.2)) = false) ↔
      (∀ z ∈ neg, Disjoint z.1 z.2) ∧
      edgesOf p ⊆ Finset.univ.filter (fun e => e.1 < e.2 ∧
        ∀ z ∈ neg, ¬pairEnds e ⊆ z.1 ∧ ¬pairEnds e ⊆ z.2) := by
  classical
  have rule (z : Finset (Fin n) × Finset (Fin n)) :
      binaryEval p (fun i => decide (i ∈ z.1)) (fun i => decide (i ∈ z.2)) = false ↔
      Disjoint z.1 z.2 ∧ ∀ e ∈ edgesOf p, ¬pairEnds e ⊆ z.1 ∧ ¬pairEnds e ⊆ z.2 := by
    rw [← Bool.not_eq_true, eval_rows p hp]
    push Not
    constructor
    · rintro ⟨d,left,right⟩
      exact ⟨d, fun e he => ⟨left e he, right e he⟩⟩
    · rintro ⟨d,h⟩
      exact ⟨d, fun e he => (h e he).1, fun e he => (h e he).2⟩
  constructor
  · intro h
    refine ⟨fun z hz => ((rule z).mp (h z hz)).1, fun e he => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1,
      fun z hz => ((rule z).mp (h z hz)).2 e he⟩
  · rintro ⟨h,sub⟩ z hz
    exact (rule z).mpr ⟨h z hz, fun e he => (Finset.mem_filter.mp (sub he)).2.2 z hz⟩

end PEqualNP.Outside.L_meta_32581_aux.Core

namespace PEqualNP.Outside.L_meta_32581_aux.Core

end PEqualNP.Outside.L_meta_32581_aux.Core

namespace PEqualNP.Outside.L_meta_32581_aux.Core

end PEqualNP.Outside.L_meta_32581_aux.Core

namespace PEqualNP.Outside.L_meta_32581_aux.Writer

open Lib.Universal
open PEqualNP.Outside.L_meta_32581_aux.Core
open scoped Classical

def negativeBank {n : ℕ} (z : Finset (Fin n) × Finset (Fin n)) : Bits :=
  bankBits z.1 ++ bankBits z.2

def endBanks {n : ℕ} (X : Finset (Fin n)) (side : Fin n → Bool) (Y : Finset (Fin n)) : Bits :=
  bankBits X ++ List.ofFn side ++ bankBits Y

def packedNegative {n : ℕ} (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits) : Bits :=
  rawHeader neg.length ++ (neg.flatMap negativeBank ++ tail)

def packedRows {n : ℕ} (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits) : Bits :=
  rawHeader pos.length ++ (pos.flatMap bankBits ++ packedNegative neg tail)

def packedInput {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits) : Bits :=
  rawHeader s ++ (rawHeader n ++ packedRows pos neg tail)

theorem bankBits_length {n : ℕ} (R : Finset (Fin n)) : (bankBits R).length = n := by
  simp [bankBits]

theorem negativeBank_length {n : ℕ} (z : Finset (Fin n) × Finset (Fin n)) :
    (negativeBank z).length = n+n := by simp [negativeBank, bankBits_length]

theorem parsedFields {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits) (input : Expr) (env : Bits)
    (eq : input.run env = packedInput s pos neg tail) :
    (readS input).run env = un s ∧ (readN input).run env = un n ∧
    (readP input).run env = un pos.length ∧
    (readPB input).run env = pos.flatMap bankBits ++ packedNegative neg tail ∧
    (readQ input).run env = un neg.length ∧ (readQB input).run env = neg.flatMap negativeBank ++ tail ∧
    (afterRows input).run env = tail := by
  have ns : (readS input).run env = un s := by
    simp only [readS, Expr.run, eq, packedInput, hd_header]
  have nn : (readN input).run env = un n := by
    simp only [readN, Expr.run, eq, packedInput, strip_header, hd_header]
  have np : (readP input).run env = un pos.length := by
    simp only [readP, Expr.run, eq, packedInput, strip_header, packedRows, hd_header]
  have bp : (readPB input).run env = pos.flatMap bankBits ++ packedNegative neg tail := by
    simp only [readPB, Expr.run, eq, packedInput, packedRows, strip_header]
  have nh : (negHeader input).run env = packedNegative neg tail := by
    simp only [negHeader, Expr.run, q40, np, nn, bp, mulU, un_length]
    exact bank_skip pos bankBits n (fun R _ => bankBits_length R) (packedNegative neg tail)
  have nq : (readQ input).run env = un neg.length := by
    simp only [readQ, Expr.run, nh, packedNegative, hd_header]
  have bq : (readQB input).run env = neg.flatMap negativeBank ++ tail := by
    simp only [readQB, Expr.run, nh, packedNegative, strip_header]
  have endEq : (afterRows input).run env = tail := by
    simp only [afterRows, Expr.run, q40, mulU, un_length, List.length_append, nq, nn, bq]
    exact bank_skip neg negativeBank (n+n) (fun z _ => negativeBank_length z) tail
  exact ⟨ns,nn,np,bp,nq,bq,endEq⟩

def truth (e : Expr) (env : Bits) : Prop := e.run env ≠ []

theorem truth_any (k f : Expr) (env : Bits) :
    truth (k.any f) env ↔ ∃ i < (k.run env).length, truth f (pairB env (un i)) := by
  simp only [truth, Expr.run, flagAny, boundedMap_spec, flagNot, sel, ne_eq]
  set xs := (List.range (k.run env).length).flatMap _
  have empty : xs = [] ↔ ∀ i < (k.run env).length, f.run (pairB env (un i)) = [] := by
    dsimp only [xs]
    rw [List.flatMap_eq_nil_iff]
    simp only [List.mem_range, q12]
    apply forall_congr' fun i => forall_congr' fun _ => ?_
    cases f.run (pairB env (un i)) <;> simp
  constructor
  · intro h
    by_contra none
    have xnil : xs = [] := empty.mpr (fun i hi => by
      by_contra ne
      exact none ⟨i,hi,ne⟩)
    simp [xnil] at h
  · rintro ⟨i,hi,h⟩
    have hx : xs ≠ [] := fun eq => h (empty.mp eq i hi)
    simp [hx]

theorem truth_or (a b : Expr) (env : Bits) :
    truth (a.bor b) env ↔ truth a env ∨ truth b env := by
  unfold truth
  simp only [Expr.run, flagOr, sel]
  split_ifs <;> simp_all

theorem truth_and (a b : Expr) (env : Bits) :
    truth (a.band b) env ↔ truth a env ∧ truth b env := by
  unfold truth
  simp only [Expr.run, flagAnd, sel]
  split_ifs <;> simp_all

theorem truth_not (a : Expr) (env : Bits) :
    truth a.bnot env ↔ ¬ truth a env := by
  unfold truth
  simp only [Expr.run, flagNot, sel]
  split_ifs <;> simp_all

theorem truth_lt (a b : Expr) (env : Bits) :
    truth (a.lt b) env ↔ (a.run env).length < (b.run env).length := by
  simp only [truth, Expr.run, flagLt_spec, ne_eq, flag_cases, decide_eq_false_iff_not, not_not]

theorem truth_get (a b : Expr) (env : Bits) :
    truth (a.get b) env ↔ (b.run env).getD (a.run env).length false = true := by
  simp only [truth, Expr.run, bitAt_spec, ne_eq, flag_cases, Bool.not_eq_false]

theorem run_select (a b c : Expr) (env : Bits) :
    (a.select b c).run env = if truth a env then c.run env else b.run env := by
  by_cases h : a.run env = [] <;> simp [Expr.run, sel, truth, h]

theorem getD_drop_index (l : Bits) (a b : ℕ) :
    (l.drop a).getD b false = l.getD (a+b) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

theorem posGet {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits)
    (input row idx : Expr) (env : Bits) (r : Fin pos.length) (i : Fin n)
    (word : input.run env = packedInput s pos neg tail)
    (rval : row.run env = un r) (ival : idx.run env = un i) :
    truth (idx.get (posBank input row)) env ↔ i ∈ pos[r] := by
  obtain ⟨_, nn, _, pb, _, _, _⟩ := parsedFields s pos neg tail input env word
  rw [truth_get]
  simp only [posBank, Expr.run, q40, getD_drop_index, mulU, rval, ival, nn, pb, un_length]
  rw [bank_access pos bankBits n (fun R _ => bankBits_length R) _ _ _ _ r.isLt i.isLt,
    bankBits_get, decide_eq_true_eq]
  rfl

theorem negGet {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits)
    (input row idx : Expr) (env : Bits) (r : Fin neg.length) (i : Fin n)
    (word : input.run env = packedInput s pos neg tail)
    (rval : row.run env = un r) (ival : idx.run env = un i) :
    (truth (idx.get (negA input row)) env ↔ i ∈ neg[r].1) ∧
    (truth (idx.get (negB input row)) env ↔ i ∈ neg[r].2) := by
  obtain ⟨_, nn, _, _, _, qb, _⟩ := parsedFields s pos neg tail input env word
  have access (j : ℕ) (hj : j < n+n) :=
    bank_access neg negativeBank (n+n) (fun z _ => negativeBank_length z) tail false r j r.isLt hj
  constructor
  · rw [truth_get]
    simp only [negA, Expr.run, q40, getD_drop_index, mulU, rval, ival, nn, qb, List.length_append, un_length]
    rw [access _ (by omega), negativeBank, List.getD_append _ _ _ _ (by simpa [bankBits_length] using i.isLt),
      bankBits_get, decide_eq_true_eq]
    rfl
  · rw [truth_get]
    simp only [negB, negA, Expr.run, q40, getD_drop_index, mulU, rval, ival, nn, qb, List.length_append, un_length]
    rw [access _ (by omega), negativeBank,
      List.getD_append_right _ _ _ _ (by rw [bankBits_length]; omega), bankBits_length, Nat.add_sub_cancel_left,
      bankBits_get, decide_eq_true_eq]
    rfl

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.Writer

open Lib.Universal PEqualNP.Outside.L_meta_32581_aux.Core
open scoped Classical

structure Data (n : ℕ) where
  s : ℕ
  pos : List (Finset (Fin n))
  neg : List (Finset (Fin n) × Finset (Fin n))
  X : Finset (Fin n)
  side : Fin n → Bool
  Y : Finset (Fin n)

def Data.word {n : ℕ} (a : Data n) := packedInput a.s a.pos a.neg (endBanks a.X a.side a.Y)
def Data.color {n : ℕ} (a : Data n) (i : Fin n) :=
  if i ∈ a.X then decide (i ∈ a.Y) else a.side i
def Data.inside {n : ℕ} (_ : Data n) (R : Finset (Fin n)) (i j : Fin n) : Prop :=
  pairEnds (i,j) ⊆ R
theorem outer_run (e : Expr) (env extra : Bits) : e.outer.run (pairB env extra) = e.run env := by
  simp only [Expr.run, unpairB_pairB]
theorem arg_run (env extra : Bits) : Expr.arg.run (pairB env extra) = extra := by
  simp only [Expr.run, unpairB_pairB]

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.Writer

open PEqualNP.Outside.L_meta_32581_aux.Core
open scoped Classical

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.Writer

open PEqualNP.Outside.L_meta_32581_aux.Core
open scoped BigOperators Classical

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.Writer

open PEqualNP.Outside.L_meta_32581_aux.Core
open scoped Classical BigOperators

noncomputable def Data.E {n : ℕ} (a : Data n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ ∀ z ∈ a.neg, ¬pairEnds e ⊆ z.1 ∧ ¬pairEnds e ⊆ z.2)

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.Writer

open PEqualNP.Outside.L_meta_32581_aux.Core
open scoped Classical BigOperators

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.Comb

open PEqualNP.Outside.L_meta_32581_aux

def pairsL (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap (fun i =>
    ((List.finRange k).filter (fun j => decide (i < j))).map (fun j => (i,j)))

theorem mem_pairsL {k : ℕ} (z : Fin k × Fin k) : z ∈ pairsL k ↔ z.1 < z.2 := by
  rcases z with ⟨i, j⟩
  simp [pairsL]

theorem nodup_pairsL (k : ℕ) : (pairsL k).Nodup := by
  unfold pairsL
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => ?_) ((List.nodup_finRange k).filter _)
    simpa using h
  · refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange k) (fun a _ b _ hab => ?_)
    intro z hz hz'
    simp only [List.mem_map, List.mem_filter] at hz hz'
    obtain ⟨j, -, rfl⟩ := hz
    obtain ⟨j', -, h⟩ := hz'
    exact hab (congrArg Prod.fst h).symm

theorem length_filter_pairsL (k : ℕ) (q : Fin k × Fin k → Bool) :
    ((pairsL k).filter q).length =
      (Finset.univ.filter (fun z : Fin k × Fin k => z.1 < z.2 ∧ q z = true)).card := by
  rw [← List.toFinset_card_of_nodup ((nodup_pairsL k).filter _)]
  congr 1
  ext z
  simp [mem_pairsL]

theorem two_cycles {m : ℕ} (p : Equiv.Perm (Fin m)) (hp : Function.Involutive p) :
    2 * (Finset.univ.filter (fun z : Fin m × Fin m => z.1 < z.2 ∧ p z.1 = z.2)).card +
      (Finset.univ.filter (fun i => p i = i)).card = m := by
  classical
  have hlow : (Finset.univ.filter (fun z : Fin m × Fin m => z.1 < z.2 ∧ p z.1 = z.2)).card =
      (Finset.univ.filter (fun i => i < p i)).card := by
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [hz.2]; exact hz.1
    · intro z hz z' hz' h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
      apply Prod.ext h
      rw [← hz.2, ← hz'.2, h]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨(i, p i), ⟨hi, rfl⟩, rfl⟩
  have hup : (Finset.univ.filter (fun i => i < p i)).card =
      (Finset.univ.filter (fun i => p i < i)).card := by
    refine Finset.card_bij (fun i _ => p i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hp i]; exact hi
    · intro i _ j _ h
      exact p.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨p j, by rw [hp j]; exact hj, hp j⟩
  have split : (Finset.univ.filter (fun i => i < p i)).card +
      (Finset.univ.filter (fun i => p i < i)).card +
      (Finset.univ.filter (fun i => p i = i)).card = m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => i < p i)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ.filter (fun i : Fin m => ¬ i < p i))) (fun i => p i < i)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have e1 : Finset.univ.filter (fun i : Fin m => ¬ i < p i ∧ p i < i) =
        Finset.univ.filter (fun i => p i < i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨not_lt.mpr h.le, h⟩
    have e2 : Finset.univ.filter (fun i : Fin m => ¬ i < p i ∧ ¬ p i < i) =
        Finset.univ.filter (fun i => p i = i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, b⟩; exact le_antisymm (not_lt.mp a) (not_lt.mp b)
      · intro h; rw [h]; exact ⟨lt_irrefl _, lt_irrefl _⟩
    rw [e1, e2] at h2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  omega

end PEqualNP.Outside.L_meta_32581_aux.Comb

namespace PEqualNP.Outside.L_meta_32581_aux.PartB

open PEqualNP.Outside.L_meta_32581_aux Comb

def Ok (v : ℕ) (A : Fin v → Fin v → Bool) (i j : Fin (v+2)) : Prop :=
  (i.val = v ∧ j.val = v+1) ∨ (∃ hi : i.val < v, ∃ hj : j.val < v, A ⟨i.val, hi⟩ ⟨j.val, hj⟩ = true)

abbrev Lhs (v : ℕ) (A : Fin v → Fin v → Bool) : Type :=
  {P : Equiv.Perm (Fin v) // Function.Involutive P ∧ ∀ i, P i ≠ i ∧ A (min i (P i)) (max i (P i)) = true}

abbrev Rhs (v : ℕ) (A : Fin v → Fin v → Bool) : Type :=
  {p : Equiv.Perm (Fin (v+2)) // Function.Involutive p ∧
    (∀ i j : Fin (v+2), i < j → p i = j → Ok v A i j) ∧
    ((pairsL (v+2)).filter (fun z => decide (p z.1 = z.2))).length = (v+3)/2}

def extF (v : ℕ) (P : Equiv.Perm (Fin v)) (i : Fin (v+2)) : Fin (v+2) :=
  if h : i.val < v then ⟨(P ⟨i.val, h⟩).val, by omega⟩
  else if i.val = v then ⟨v+1, by omega⟩ else ⟨v, by omega⟩

theorem extF_lt (v : ℕ) (P : Equiv.Perm (Fin v)) (i : Fin (v+2)) (h : i.val < v) :
    extF v P i = ⟨(P ⟨i.val, h⟩).val, by omega⟩ := by
  simp [extF, h]

theorem extF_v (v : ℕ) (P : Equiv.Perm (Fin v)) (i : Fin (v+2)) (h : i.val = v) :
    extF v P i = ⟨v+1, by omega⟩ := by
  have h1 : ¬ i.val < v := by omega
  simp [extF, h1, h]

theorem extF_v1 (v : ℕ) (P : Equiv.Perm (Fin v)) (i : Fin (v+2)) (h : i.val = v+1) :
    extF v P i = ⟨v, by omega⟩ := by
  have h1 : ¬ i.val < v := by omega
  have h2 : ¬ i.val = v := by omega
  simp [extF, h1, h2]

theorem extF_inv (v : ℕ) (P : Equiv.Perm (Fin v)) (hP : Function.Involutive P) :
    Function.Involutive (extF v P) := by
  intro i
  unfold extF
  by_cases h : i.val < v
  · have h2 : (P ⟨i.val, h⟩).val < v := (P ⟨i.val, h⟩).isLt
    simp only [h, dite_true, h2]
    apply Fin.ext
    simp only
    have := hP ⟨i.val, h⟩
    rw [Fin.eta]
    exact congrArg Fin.val this
  · by_cases h' : i.val = v
    · simp only [h, dite_false, h', ite_true]
      apply Fin.ext; simp; omega
    · simp only [h, dite_false, h', ite_false]
      apply Fin.ext; simp; omega

theorem rhs_props (v : ℕ) (A : Fin v → Fin v → Bool) (p : Rhs v A) :
    v % 2 = 0 ∧ (∀ i, p.1 i ≠ i) ∧ p.1 ⟨v, by omega⟩ = ⟨v+1, by omega⟩ ∧
      p.1 ⟨v+1, by omega⟩ = ⟨v, by omega⟩ ∧ ∀ i : Fin (v+2), i.val < v → (p.1 i).val < v := by
  obtain ⟨p, hinv, hok, hcnt⟩ := p
  dsimp only
  have two := two_cycles p hinv
  rw [length_filter_pairsL] at hcnt
  simp only [decide_eq_true_eq] at hcnt
  rw [hcnt] at two
  have hv : v % 2 = 0 := by omega
  have hfix : (Finset.univ.filter (fun i => p i = i)).card = 0 := by omega
  have nofix : ∀ i, p i ≠ i := by
    intro i hi
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hfix
    exact hfix (Finset.mem_univ i) hi
  have pv : p ⟨v, by omega⟩ = ⟨v+1, by omega⟩ := by
    set j := p ⟨v, by omega⟩ with hj
    have hne : j ≠ ⟨v, by omega⟩ := nofix _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have back : p j = ⟨v, by omega⟩ := by rw [hj, hinv]
      rcases hok j ⟨v, by omega⟩ hlt back with ⟨h1, _⟩ | ⟨_, h2, _⟩
      · rw [Fin.lt_def] at hlt; simp only at hlt; omega
      · simp at h2
    · apply Fin.ext
      have := j.isLt
      rw [Fin.lt_def] at hgt
      simp only at hgt ⊢
      omega
  have pv1 : p ⟨v+1, by omega⟩ = ⟨v, by omega⟩ := by
    rw [← pv, hinv]
  refine ⟨hv, nofix, pv, pv1, fun i hi => ?_⟩
  by_contra hge
  push_neg at hge
  have hlt := (p i).isLt
  by_cases e : (p i).val = v
  · have : p i = ⟨v, by omega⟩ := Fin.ext e
    have := congrArg p this
    rw [hinv, pv] at this
    rw [this] at hi; simp at hi
  · have : p i = ⟨v+1, by omega⟩ := Fin.ext (show (p i).val = v + 1 by omega)
    have := congrArg p this
    rw [hinv, pv1] at this
    rw [this] at hi; simp at hi

def restrF (v : ℕ) (A : Fin v → Fin v → Bool) (p : Rhs v A) (i : Fin v) : Fin v :=
  ⟨(p.1 ⟨i.val, by omega⟩).val, (rhs_props v A p).2.2.2.2 ⟨i.val, by omega⟩ i.isLt⟩

theorem restrF_inv (v : ℕ) (A : Fin v → Fin v → Bool) (p : Rhs v A) :
    Function.Involutive (restrF v A p) := by
  intro i
  apply Fin.ext
  simp only [restrF]
  have := p.2.1 ⟨i.val, by omega⟩
  simp only [Fin.eta]
  exact congrArg Fin.val this

def toR (v : ℕ) (A : Fin v → Fin v → Bool) (P : Lhs v A) : Rhs v A := by
  refine ⟨(extF_inv v P.1 P.2.1).toPerm _, Function.Involutive.toPerm_involutive _, ?_, ?_⟩
  · intro i j hij hpj
    rw [Function.Involutive.coe_toPerm] at hpj
    by_cases hi : i.val < v
    · rw [extF_lt v P.1 i hi] at hpj
      right
      have hval : (P.1 ⟨i.val, hi⟩).val = j.val := congrArg Fin.val hpj
      have hjv : j.val < v := hval ▸ (P.1 ⟨i.val, hi⟩).isLt
      refine ⟨hi, hjv, ?_⟩
      have hA := (P.2.2 ⟨i.val, hi⟩).2
      have hpj' : P.1 ⟨i.val, hi⟩ = ⟨j.val, hjv⟩ := Fin.ext hval
      rw [hpj'] at hA
      have hlt : (⟨i.val, hi⟩ : Fin v) < ⟨j.val, hjv⟩ := by
        rw [Fin.lt_def] at hij ⊢; exact hij
      rwa [min_eq_left hlt.le, max_eq_right hlt.le] at hA
    · by_cases hv : i.val = v
      · left; refine ⟨hv, ?_⟩
        rw [extF_v v P.1 i hv] at hpj
        rw [← hpj]
      · exfalso
        have : i.val = v + 1 := by have := i.isLt; omega
        have := j.isLt
        rw [Fin.lt_def] at hij
        omega
  ·
    have hP := P.2
    have two := two_cycles P.1 hP.1
    have nofix : (Finset.univ.filter (fun i => P.1 i = i)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h; exact (hP.2 i).1 h
    rw [nofix] at two
    set q := (extF_inv v P.1 P.2.1).toPerm _
    have twoq := two_cycles q (Function.Involutive.toPerm_involutive _)
    have nofixq : (Finset.univ.filter (fun i => q i = i)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h
      simp only [q, Function.Involutive.coe_toPerm] at h
      by_cases hi : i.val < v
      · rw [extF_lt v P.1 i hi] at h
        apply (hP.2 ⟨i.val, hi⟩).1
        apply Fin.ext
        have h' := congrArg Fin.val h
        exact h'
      · by_cases hv : i.val = v
        · rw [extF_v v P.1 i hv] at h
          have := congrArg Fin.val h; simp only at this; omega
        · rw [extF_v1 v P.1 i (by have := i.isLt; omega)] at h
          have := congrArg Fin.val h; simp only at this; omega
    rw [nofixq] at twoq
    rw [length_filter_pairsL]
    simp only [decide_eq_true_eq]
    omega

def toL (v : ℕ) (A : Fin v → Fin v → Bool) (p : Rhs v A) : Lhs v A := by
  refine ⟨(restrF_inv v A p).toPerm _, Function.Involutive.toPerm_involutive _, fun i => ⟨?_, ?_⟩⟩
  · rw [Function.Involutive.coe_toPerm]
    intro h
    apply (rhs_props v A p).2.1 ⟨i.val, by omega⟩
    apply Fin.ext
    have := congrArg Fin.val h
    simpa [restrF] using this
  · rw [Function.Involutive.coe_toPerm]
    have hne : restrF v A p i ≠ i := by
      intro h
      apply (rhs_props v A p).2.1 ⟨i.val, by omega⟩
      apply Fin.ext
      have := congrArg Fin.val h
      simpa [restrF] using this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]

      set j := restrF v A p i with hj
      have hpj : p.1 ⟨j.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        have : (⟨j.val, by omega⟩ : Fin (v+2)) = p.1 ⟨i.val, by omega⟩ := Fin.ext (by simp [j, restrF])
        rw [this, p.2.1]
      have hlt' : (⟨j.val, by omega⟩ : Fin (v+2)) < ⟨i.val, by omega⟩ := by
        rw [Fin.lt_def] at hlt ⊢; exact hlt
      rcases p.2.2.1 _ _ hlt' hpj with ⟨h1, _⟩ | ⟨_, _, hA⟩
      · have := j.isLt; simp only at h1; omega
      · simpa using hA
    · rw [min_eq_left hgt.le, max_eq_right hgt.le]
      set j := restrF v A p i with hj
      have hpi : p.1 ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩ := Fin.ext (by simp [j, restrF])
      have hgt' : (⟨i.val, by omega⟩ : Fin (v+2)) < ⟨j.val, by omega⟩ := by
        rw [Fin.lt_def] at hgt ⊢; exact hgt
      rcases p.2.2.1 _ _ hgt' hpi with ⟨h1, _⟩ | ⟨_, _, hA⟩
      · have := i.isLt; simp only at h1; omega
      · simpa using hA

theorem partB_card (v : ℕ) (A : Fin v → Fin v → Bool) : Nat.card (Lhs v A) = Nat.card (Rhs v A) := by
  apply Nat.card_congr
  refine ⟨toR v A, toL v A, ?_, ?_⟩
  · intro P
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply Fin.ext
    show (extF v P.1 ⟨i.val, by omega⟩).val = (P.1 i).val
    rw [extF_lt v P.1 ⟨i.val, by omega⟩ i.isLt]
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have props := rhs_props v A p
    simp only [toL, toR, Function.Involutive.coe_toPerm]
    by_cases hi : i.val < v
    · rw [extF_lt _ _ i hi]
      apply Fin.ext
      simp [restrF]
    · by_cases hv : i.val = v
      · rw [extF_v _ _ i hv]
        have : i = ⟨v, by omega⟩ := Fin.ext hv
        rw [this, props.2.2.1]
      · have hv1 : i.val = v + 1 := by have := i.isLt; omega
        rw [extF_v1 _ _ i hv1]
        have : i = ⟨v+1, by omega⟩ := Fin.ext hv1
        rw [this, props.2.2.2.1]

end PEqualNP.Outside.L_meta_32581_aux.PartB

namespace PEqualNP.Outside.L_meta_32581_aux.PartB

open PEqualNP.Outside.L_meta_32581_aux Comb Core

def probe2 {k : ℕ} (f : (Fin k → Bool) → (Fin k → Bool) → Bool) (z : Fin k × Fin k) : Bool :=
  f (fun i => decide (i = z.1 ∨ i = z.2)) (fun _ => false)

def edgeL (v : ℕ) (A : Fin v → Fin v → Bool) : List (ℕ × ℕ) :=
  ((pairsL v).filter (fun z => A z.1 z.2)).map (fun z => (z.1.val, z.2.val))

def banL (v : ℕ) (A : Fin v → Fin v → Bool) : List (Fin (v+2) × Fin (v+2)) :=
  (pairsL (v+2)).filter (fun z => decide ((z.1.val, z.2.val) ∉ (v, v+1) :: edgeL v A))

def validB (v : ℕ) (A : Fin v → Fin v → Bool)
    (f : (Fin (v+2) → Bool) → (Fin (v+2) → Bool) → Bool) : Prop :=
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*(v+2) ∧
    PEqualNP.Represents.Represents (fun i j : Fin (v+2) => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
  (∀ z ∈ banL v A, probe2 f z = false) ∧ ((pairsL (v+2)).filter (probe2 f)).length = (v+2+1)/2

theorem mem_edgeL (v : ℕ) (A : Fin v → Fin v → Bool) (a b : ℕ) :
    (a, b) ∈ edgeL v A ↔ ∃ ha : a < v, ∃ hb : b < v, a < b ∧ A ⟨a, ha⟩ ⟨b, hb⟩ = true := by
  simp only [edgeL, List.mem_map, List.mem_filter, mem_pairsL, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hij, hA⟩, rfl, rfl⟩
    exact ⟨i.isLt, j.isLt, hij, hA⟩
  · rintro ⟨ha, hb, hab, hA⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨hab, hA⟩, rfl, rfl⟩

theorem mem_banL (v : ℕ) (A : Fin v → Fin v → Bool) (z : Fin (v+2) × Fin (v+2)) :
    z ∈ banL v A ↔ z.1 < z.2 ∧ ¬ Ok v A z.1 z.2 := by
  simp only [banL, List.mem_filter, mem_pairsL, decide_eq_true_eq, List.mem_cons,
    Prod.mk.injEq, not_or, mem_edgeL]
  unfold Ok
  constructor
  · rintro ⟨hlt, h1, h2⟩
    refine ⟨hlt, ?_⟩
    rintro (h | ⟨hi, hj, hA⟩)
    · exact h1 h
    · exact h2 ⟨hi, hj, hlt, hA⟩
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, fun e => h (Or.inl e), ?_⟩
    rintro ⟨hi, hj, -, hA⟩
    exact h (Or.inr ⟨hi, hj, hA⟩)

theorem probe2_eval {k : ℕ} (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p)
    (z : Fin k × Fin k) (lt : z.1 < z.2) :
    probe2 (binaryEval p) z = decide (p z.1 = z.2) := by
  have h := pair_probe p hp z lt
  have e : (fun i => decide (i = z.1 ∨ i = z.2)) = (fun i => decide (i ∈ pairEnds z)) := by
    funext i; simp [pairEnds]
  unfold probe2
  rw [e]
  by_cases hz : p z.1 = z.2
  · rw [h.mpr (by simp [edgesOf, lt, hz])]; simp [hz]
  · have : binaryEval p (fun i => decide (i ∈ pairEnds z)) (fun _ => false) ≠ true := by
      rw [Ne, h]; simp [edgesOf, hz]
    simp only [Bool.not_eq_true] at this
    rw [this]; simp [hz]

theorem filter_probe2 {k : ℕ} (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p) :
    (pairsL k).filter (probe2 (binaryEval p)) = (pairsL k).filter (fun z => decide (p z.1 = z.2)) := by
  apply List.filter_congr
  intro z hz
  exact probe2_eval p hp z ((mem_pairsL z).mp hz)

theorem partB_valid_card (v : ℕ) (A : Fin v → Fin v → Bool) :
    Nat.card {f // validB v A f} = Nat.card (Rhs v A) := by
  classical
  have hk : 2 ≤ v + 2 := by omega
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun p => ⟨binaryEval p.1, ?_, ?_, ?_⟩) ⟨?_, ?_⟩
  · exact (Circuits.L8_thm (v+2) hk _).mpr
      ⟨p.1, ⟨p.2.1, fun _ _ => rfl⟩, fun q hq =>
        binaryEval_injective hq.1 p.2.1 (funext fun x => funext fun y => (hq.2 x y).symm)⟩
  · intro z hz
    rw [mem_banL] at hz
    rw [probe2_eval p.1 p.2.1 z hz.1]
    simp only [decide_eq_false_iff_not]
    intro h
    exact hz.2 (p.2.2.1 z.1 z.2 hz.1 h)
  · rw [filter_probe2 p.1 p.2.1]
    exact p.2.2.2
  · intro p q eq
    exact Subtype.ext (binaryEval_injective p.2.1 q.2.1 (congrArg Subtype.val eq))
  · rintro ⟨f, hC, hban, hcnt⟩
    obtain ⟨p, ⟨hp, hf⟩, _⟩ := (Circuits.L8_thm (v+2) hk f).mp hC
    have ef : f = binaryEval p := funext fun x => funext fun y => hf x y
    subst ef
    refine ⟨⟨p, hp, fun i j hij hpj => ?_, ?_⟩, rfl⟩
    · by_contra hno
      have hb := hban (i, j) ((mem_banL v A (i, j)).mpr ⟨hij, hno⟩)
      rw [probe2_eval p hp (i, j) hij] at hb
      simp at hb
      exact hb hpj
    · rw [← filter_probe2 p hp]
      exact hcnt

end PEqualNP.Outside.L_meta_32581_aux.PartB

namespace PEqualNP.Outside.L_meta_32581_aux.Writer

open Lib.Universal

theorem takeN_short (cap x : Bits) (h : x.length ≤ cap.length) : takeN cap x = x := by
  rw [q12]; exact List.take_of_length_le h

theorem map_run (cap cnt body : Expr) (env : Bits) :
    (Expr.map cap cnt body).run env = (List.range (cnt.run env).length).flatMap
      (fun i => takeN (cap.run env) (body.run (pairB env (un i)))) := by
  simp only [Expr.run, boundedMap_spec]

def IsFlag (e : Expr) : Prop := ∀ env, e.run env = [] ∨ e.run env = [true]

theorem sel_cases (f a b : Bits) (ha : a = [] ∨ a = [true]) (hb : b = [] ∨ b = [true]) :
    sel f a b = [] ∨ sel f a b = [true] := by
  unfold sel; split_ifs <;> assumption

theorem isFlag_lt (a b : Expr) : IsFlag (a.lt b) := by
  intro env
  simp only [Expr.run, flagLt, flagNot]
  exact sel_cases _ _ _ (Or.inr rfl) (Or.inl rfl)

theorem isFlag_get (a b : Expr) : IsFlag (a.get b) := by
  intro env
  simp only [Expr.run, bitAt, q17]
  split <;> simp

theorem isFlag_and (a b : Expr) : IsFlag (a.band b) := by
  intro env
  simp only [Expr.run, flagAnd]
  exact sel_cases _ _ _ (Or.inl rfl) (sel_cases _ _ _ (Or.inl rfl) (Or.inr rfl))

theorem isFlag_run {e : Expr} (h : IsFlag e) (env : Bits) :
    e.run env = flag (decide (e.run env ≠ [])) := by
  rcases h env with h' | h' <;> rw [h'] <;> rfl

theorem flag_length_le (b : Bool) : (flag b).length ≤ 1 := by cases b <;> simp [flag]

theorem flatMap_flag {α : Type*} (l : List α) (g : α → Bool) :
    l.flatMap (fun a => flag (g a)) = un (l.filter g).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases g a <;> simp [flag, un, List.replicate_succ]

theorem map_flags (cnt body : Expr) (hb : IsFlag body) (env : Bits) :
    (Expr.map (.lit [true]) cnt body).run env =
      un ((List.range (cnt.run env).length).filter
        (fun i => decide (body.run (pairB env (un i)) ≠ []))).length := by
  rw [map_run, ← flatMap_flag]
  apply List.flatMap_congr
  intro i _
  have h := isFlag_run hb (pairB env (un i))
  rw [takeN_short _ _ (by rw [h]; exact flag_length_le _)]
  exact h

theorem run_eq_flag_of_truth {e : Expr} (hf : IsFlag e) (env : Bits) (P : Prop) [Decidable P]
    (h : truth e env ↔ P) : e.run env = flag (decide P) := by
  rcases hf env with h' | h'
  · have hP : ¬ P := fun hp => (h.mpr hp) h'
    rw [h', decide_eq_false hP]; rfl
  · have hP : P := h.mp (by unfold truth; rw [h']; simp)
    rw [h', decide_eq_true hP]; rfl

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.Comb

theorem getD_flatMap {α β : Type*} (l : List α) (f : α → List β) (d : β) :
    ∀ (i : ℕ) (hi : i < l.length) (r : ℕ), r < (f l[i]).length →
      (l.flatMap f).getD (((l.take i).map (fun a => (f a).length)).sum + r) d = (f l[i]).getD r d := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi r hr
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
        List.getElem_cons_zero] at hr ⊢
      exact List.getD_append _ _ _ _ hr
    | succ i =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.getElem_cons_succ] at hr ⊢
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show (f a).length + (List.map (fun a => (f a).length) (List.take i l)).sum + r - (f a).length =
        (List.map (fun a => (f a).length) (List.take i l)).sum + r by omega]
      exact ih i (by omega) r hr

theorem range_filter_gt (a v : ℕ) :
    (List.range v).filter (fun b => decide (a < b)) = List.range' (a+1) (v - (a+1)) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : a < v
    · simp only [List.filter_cons, List.filter_nil, h, decide_true, ite_true]
      rw [show v + 1 - (a + 1) = (v - (a+1)) + 1 by omega, List.range'_concat]
      congr 2; omega
    · simp only [List.filter_cons, List.filter_nil, h, decide_false, List.append_nil]
      rw [show v + 1 - (a+1) = v - (a+1) by omega]
      simp

def rowL (k : ℕ) (a : Fin k) : List (Fin k × Fin k) :=
  ((List.finRange k).filter (fun j => decide (a < j))).map (fun j => (a,j))

theorem pairsL_eq (k : ℕ) : pairsL k = (List.finRange k).flatMap (rowL k) := rfl

theorem rowL_val (k : ℕ) (a : Fin k) :
    ((List.finRange k).filter (fun j => decide (a < j))).map Fin.val = List.range' (a.val+1) (k - (a.val+1)) := by
  rw [← range_filter_gt, ← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1

theorem rowL_length (k : ℕ) (a : Fin k) : (rowL k a).length = k - (a.val+1) := by
  have := congrArg List.length (rowL_val k a)
  simp only [List.length_map, List.length_range'] at this
  simp only [rowL, List.length_map, this]

theorem rowL_get (k : ℕ) (a b : Fin k) (hab : a < b) (d : Fin k × Fin k) :
    (rowL k a).getD (b.val - a.val - 1) d = (a, b) := by
  have hab' : a.val < b.val := hab
  have hb := b.isLt
  have hlen : b.val - a.val - 1 < (rowL k a).length := by rw [rowL_length]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [rowL, List.getElem_map]
  congr 1
  apply Fin.ext
  have hl : b.val - a.val - 1 < ((List.finRange k).filter (fun j => decide (a < j))).length := by
    simpa [rowL] using hlen
  have h2 := congrArg (fun l => l[b.val - a.val - 1]?) (rowL_val k a)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some] at h2
  rw [List.getElem?_range' (by omega)] at h2
  simp only [Option.some.injEq] at h2
  rw [h2]; omega

def pairPos (k a b : ℕ) : ℕ := ((List.range a).map (fun c => k - (c+1))).sum + (b - a - 1)

theorem pairsL_getD {β : Type*} (k : ℕ) (g : Fin k × Fin k → β) (d : β) (a b : Fin k) (hab : a < b) :
    ((pairsL k).map g).getD (pairPos k a b) d = g (a, b) := by
  have ha : a.val < (List.finRange k).length := by simp
  have hfa : (List.finRange k)[a.val] = a := by simp
  have hab' : a.val < b.val := hab
  have hr : b.val - a.val - 1 < ((rowL k a).map g).length := by
    simp only [List.length_map, rowL_length]; have := b.isLt; omega
  have key := getD_flatMap (List.finRange k) (fun c => (rowL k c).map g) d a.val ha (b.val - a.val - 1)
    (by rw [hfa]; exact hr)
  rw [hfa] at key
  have sums : ((List.take a.val (List.finRange k)).map (fun c => ((rowL k c).map g).length)).sum =
      ((List.range a.val).map (fun c => k - (c+1))).sum := by
    congr 1
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, List.length_map,
        rowL_length, List.getElem_range]
      rfl
  rw [pairsL_eq, List.map_flatMap, pairPos, ← sums, key]
  rw [List.getD_eq_getElem _ _ hr, List.getElem_map]
  have hr' : b.val - a.val - 1 < (rowL k a).length := by simpa using hr
  have := rowL_get k a b hab (a, a)
  rw [List.getD_eq_getElem _ _ hr'] at this
  rw [this]

end PEqualNP.Outside.L_meta_32581_aux.Comb

namespace PEqualNP.Outside.L_meta_32581_aux.Comb

theorem count_range_lt (n m : ℕ) : ((List.range n).filter (fun i => decide (i < m))).length = min n m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < m
    · simp [h]; omega
    · simp [h]; omega

theorem flatMap_ite_nil {α β : Type*} (l : List α) (p : α → Bool) (G : α → List β) :
    l.flatMap (fun a => if p a then G a else []) = (l.filter p).flatMap G := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases p a <;> simp

theorem pairs_flatMap {β : Type*} (k : ℕ) (F : Fin k × Fin k → List β) :
    (List.finRange k).flatMap (fun i => (List.finRange k).flatMap (fun j => if i < j then F (i,j) else [])) =
      (pairsL k).flatMap F := by
  rw [pairsL, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  rw [List.flatMap_map, ← flatMap_ite_nil]
  apply List.flatMap_congr
  intro j _
  by_cases h : i < j <;> simp [h]

theorem flatMap_range_fin {β : Type*} (k : ℕ) (F : ℕ → List β) :
    (List.range k).flatMap F = (List.finRange k).flatMap (fun i => F i.val) := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (c : ℕ) (h : ∀ a ∈ l, (f a).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

end PEqualNP.Outside.L_meta_32581_aux.Comb

namespace PEqualNP.Outside.L_meta_32581_aux.Writer

open Lib.Universal Comb

theorem map2_run (Cout Cin cnt body : Expr) (env : Bits) (n : ℕ) (hcnt : cnt.run env = un n)
    (hin : ∀ i j, i < n → j < n →
      (body.run (pairB (pairB env (un i)) (un j))).length ≤ (Cin.run (pairB env (un i))).length)
    (hout : ∀ i, i < n → ((List.range n).flatMap
      (fun j => body.run (pairB (pairB env (un i)) (un j)))).length ≤ (Cout.run env).length) :
    (Expr.map Cout cnt (Expr.map Cin cnt.outer body)).run env =
      (List.range n).flatMap (fun i => (List.range n).flatMap
        (fun j => body.run (pairB (pairB env (un i)) (un j)))) := by
  rw [map_run, hcnt, un_length]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [map_run]
  have hc : (cnt.outer.run (pairB env (un i))) = un n := by
    simp only [Expr.run, unpairB_pairB, hcnt]
  rw [hc, un_length]
  have inner : (List.range n).flatMap (fun j => takeN (Cin.run (pairB env (un i)))
      (body.run (pairB (pairB env (un i)) (un j)))) =
      (List.range n).flatMap (fun j => body.run (pairB (pairB env (un i)) (un j))) := by
    apply List.flatMap_congr
    intro j hj
    rw [List.mem_range] at hj
    exact takeN_short _ _ (hin i j hi hj)
  rw [inner]
  exact takeN_short _ _ (hout i hi)

end PEqualNP.Outside.L_meta_32581_aux.Writer

namespace PEqualNP.Outside.L_meta_32581_aux.RevQ

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal Lib.Machines Comb PartB Core

def V0 : Expr := Expr.arg.head
def ADJ0 : Expr := Expr.arg.strip
def K0 : Expr := V0.append (.lit [true,true])

def targetE : Expr := .map (.lit [true]) (V0.append (.lit [true,true,true]))
    (((Expr.arg.append Expr.arg).append (.lit [true])).lt (V0.outer.append (.lit [true,true,true])))

def posE : Expr :=
  (Expr.map V0.outer.outer Expr.arg.outer (.drop (Expr.arg.append (.lit [true])) V0.outer.outer.outer)).append
    (.drop (Expr.arg.outer.append (.lit [true])) Expr.arg)

def okE : Expr := (Expr.arg.outer.lt V0.outer.outer).bnot.bor
  ((Expr.arg.lt V0.outer.outer).band (posE.get ADJ0.outer.outer))

def bannedE : Expr := (Expr.arg.outer.lt Expr.arg).band okE.bnot

def banLenE : Expr := .map K0 K0 (.map (.lit [true]) K0.outer bannedE)

def eqE (a b : Expr) : Expr := (a.lt b).bnot.band (b.lt a).bnot

def pairBankE : Expr := .map (.lit [true]) K0.outer.outer
  (.select ((eqE Expr.arg Expr.arg.outer.outer).bor (eqE Expr.arg Expr.arg.outer)) (.lit [false]) (.lit [true]))

def zerosE : Expr := .map (.lit [true]) K0.outer.outer (.lit [false])

def banBanksE : Expr := .map (K0.mul (K0.append K0)) K0
  (.map (K0.outer.append K0.outer) K0.outer (.select bannedE (.lit []) (pairBankE.append zerosE)))

def reverseQE : Expr :=
  (((((targetE.append (.lit [false])).append K0).append (.lit [false, false])).append banLenE).append
    (.lit [false])).append banBanksE

def reverseQ (w : Bits) : Bits := reverseQE.run (pairB [] w)

theorem reverseQ_fast :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x) reverseQ,
      ∀ i, Finite (M.tm.Γ i) :=
  cpt_to_fast (f := reverseQ) (show CPTs (fun x => reverseQE.run (pairB [] x)) from
    cpt_comp (cpt_pairB2 (cpt_const []) cpt_id) reverseQE.fast)

section spec

variable (v : ℕ) (A : Fin v → Fin v → Bool)

def adj : Bits := (pairsL v).map (fun z => A z.1 z.2)

def top : Bits := pairB [] (rawHeader v ++ adj v A)

theorem V0_run : V0.run (top v A) = un v := by
  simp only [V0, Expr.run, top, unpairB_pairB, hd_header]

theorem ADJ0_run : ADJ0.run (top v A) = adj v A := by
  simp only [ADJ0, Expr.run, top, unpairB_pairB, strip_header]

theorem K0_run : K0.run (top v A) = un (v+2) := by
  simp only [K0, Expr.run, V0_run, un, List.replicate_add]
  rfl

theorem decide_flag_ne (b : Bool) : decide (flag b ≠ []) = b := by cases b <;> rfl

instance (i j : Fin (v+2)) : Decidable (Ok v A i j) := by unfold Ok; infer_instance

theorem targetE_run : targetE.run (top v A) = un ((v+2+1)/2) := by
  rw [targetE, map_flags _ _ (isFlag_lt _ _)]
  congr 1
  have key : ∀ i, (((Expr.arg.append Expr.arg).append (Expr.lit [true])).lt
      ((V0.outer).append (Expr.lit [true,true,true]))).run (pairB (top v A) (un i)) =
      flag (decide (i < (v+3)/2)) := by
    intro i
    simp only [Expr.run, unpairB_pairB, V0_run, flagLt_spec, List.length_append, un_length,
      List.length_cons, List.length_nil]
    congr 1
    apply decide_eq_decide.mpr
    omega
  simp only [key, decide_flag_ne]
  simp only [Expr.run, V0_run, List.length_append, un_length, List.length_cons, List.length_nil]
  rw [count_range_lt]
  omega

theorem posE_length (i j : ℕ) :
    (posE.run (pairB (pairB (top v A) (un i)) (un j))).length = pairPos v i j := by
  simp only [posE, Expr.run, unpairB_pairB, V0_run, boundedMap_spec, List.length_append, q40,
    un_length, List.length_flatMap, q12, List.length_take, List.length_drop, List.length_cons,
    List.length_nil, pairPos]
  congr 1
  all_goals (try congr 1)
  all_goals (try (apply List.map_congr_left; intro c _; omega))
  all_goals (try omega)

theorem adjBit (i j : ℕ) (hij : i < j) (hj : j < v) :
    (adj v A).getD (pairPos v i j) false = A ⟨i, by omega⟩ ⟨j, hj⟩ := by
  have := pairsL_getD v (fun z => A z.1 z.2) false ⟨i, by omega⟩ ⟨j, hj⟩ hij
  exact this

theorem bannedE_truth (i j : ℕ) (hi : i < v+2) (hj : j < v+2) :
    truth bannedE (pairB (pairB (top v A) (un i)) (un j)) ↔ i < j ∧ ¬ Ok v A ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [bannedE, truth_and, truth_lt, truth_not, okE, truth_or, truth_not, truth_lt, truth_and,
    truth_lt, truth_get]
  simp only [Expr.run, unpairB_pairB, V0_run, un_length, ADJ0_run]
  rw [posE_length]
  constructor
  · rintro ⟨hij, hno⟩
    refine ⟨hij, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨hi', hj', hA⟩)
    · exact hno (Or.inl (by simp only at h1; omega))
    · apply hno; right
      refine ⟨hj', ?_⟩
      rw [adjBit v A i j hij hj']
      exact hA
  · rintro ⟨hij, hno⟩
    refine ⟨hij, ?_⟩
    rintro (h1 | ⟨hj', hA⟩)
    · apply hno; left
      simp only
      constructor <;> omega
    · rw [adjBit v A i j hij hj'] at hA
      exact hno (Or.inr ⟨show i < v by omega, hj', hA⟩)

theorem bannedE_flag (i j : ℕ) (hi : i < v+2) (hj : j < v+2) :
    bannedE.run (pairB (pairB (top v A) (un i)) (un j)) =
      flag (decide (i < j ∧ ¬ Ok v A ⟨i, hi⟩ ⟨j, hj⟩)) := by
  exact run_eq_flag_of_truth (isFlag_and _ _) _ _ (bannedE_truth v A i j hi hj)

theorem banL_eq : banL v A = (pairsL (v+2)).filter (fun z => decide (¬ Ok v A z.1 z.2)) := by
  apply List.filter_congr
  intro z hz
  have hz' := (mem_pairsL z).mp hz
  apply decide_eq_decide.mpr
  have := mem_banL v A z
  simp only [banL, List.mem_filter, decide_eq_true_eq] at this
  constructor
  · intro h; exact (this.mp ⟨hz, h⟩).2
  · intro h; exact (this.mpr ⟨hz', h⟩).2

theorem cells_banned (G : Fin (v+2) × Fin (v+2) → Bits) (body : Expr)
    (hcell : ∀ i j : Fin (v+2), body.run (pairB (pairB (top v A) (un i.val)) (un j.val)) =
      if i.val < j.val ∧ ¬ Ok v A i j then G (i, j) else []) :
    (List.range (v+2)).flatMap (fun i => (List.range (v+2)).flatMap
      (fun j => body.run (pairB (pairB (top v A) (un i)) (un j)))) = (banL v A).flatMap G := by
  rw [flatMap_range_fin]
  simp only [flatMap_range_fin (v+2) (fun j => body.run (pairB (pairB (top v A) (un _)) (un j)))]
  have e : ∀ i j : Fin (v+2), (if i.val < j.val ∧ ¬ Ok v A i j then G (i, j) else []) =
      if i < j then (if ¬ Ok v A i j then G (i,j) else []) else [] := by
    intro i j
    by_cases h : i < j
    · have h' : i.val < j.val := h
      simp [h, h']
    · have h' : ¬ i.val < j.val := h
      simp [h, h']
  simp only [hcell, e]
  rw [pairs_flatMap (v+2) (fun z => if ¬ Ok v A z.1 z.2 then G z else []), banL_eq]
  rw [← flatMap_ite_nil (pairsL (v+2)) (fun z => decide (¬ Ok v A z.1 z.2)) G]
  apply List.flatMap_congr
  intro z _
  by_cases h : Ok v A z.1 z.2 <;> simp [h]

theorem banLenE_run : banLenE.run (top v A) = un (banL v A).length := by
  have hcell : ∀ i j : Fin (v+2), bannedE.run (pairB (pairB (top v A) (un i.val)) (un j.val)) =
      if i.val < j.val ∧ ¬ Ok v A i j then [true] else [] := by
    intro i j
    rw [bannedE_flag v A i.val j.val i.isLt j.isLt]
    simp only [Fin.eta]
    by_cases h : i.val < j.val ∧ ¬ Ok v A i j <;> simp [h, flag]
  have len : ∀ i j, i < v+2 → j < v+2 →
      (bannedE.run (pairB (pairB (top v A) (un i)) (un j))).length ≤ 1 := by
    intro i j hi hj
    rw [bannedE_flag v A i j hi hj]; exact flag_length_le _
  rw [banLenE, map2_run K0 (.lit [true]) K0 bannedE (top v A) (v+2) (K0_run v A)
    (fun i j hi hj => len i j hi hj)]
  · rw [cells_banned v A (fun _ => [true]) bannedE hcell]
    have := flatMap_flag (banL v A) (fun _ => true)
    rw [List.filter_true] at this
    exact this
  · intro i hi
    simp only [K0_run, un_length]
    calc ((List.range (v+2)).flatMap (fun j => bannedE.run (pairB (pairB (top v A) (un i)) (un j)))).length
        ≤ (List.range (v+2)).length * 1 :=
          length_flatMap_le _ _ 1 (fun j hj => len i j hi (List.mem_range.mp hj))
      _ = v + 2 := by simp

theorem pairBankE_run (i j : Fin (v+2)) :
    pairBankE.run (pairB (pairB (top v A) (un i.val)) (un j.val)) = bankBits {i, j} := by
  rw [pairBankE, map_run]
  simp only [Expr.run, unpairB_pairB, K0_run, un_length]
  rw [flatMap_range_fin]
  simp only [bankBits]
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro l _
  rw [takeN_short _ _ (by unfold sel; split_ifs <;> simp)]
  have h1 : (eqE Expr.arg Expr.arg.outer.outer).run
      (pairB (pairB (pairB (top v A) (un i.val)) (un j.val)) (un l.val)) = flag (decide (l = i)) := by
    apply run_eq_flag_of_truth (isFlag_and _ _)
    rw [truth_and, truth_not, truth_not, truth_lt, truth_lt]
    simp only [Expr.run, unpairB_pairB, un_length]
    rw [Fin.ext_iff]; omega
  have h2 : (eqE Expr.arg Expr.arg.outer).run
      (pairB (pairB (pairB (top v A) (un i.val)) (un j.val)) (un l.val)) = flag (decide (l = j)) := by
    apply run_eq_flag_of_truth (isFlag_and _ _)
    rw [truth_and, truth_not, truth_not, truth_lt, truth_lt]
    simp only [Expr.run, unpairB_pairB, un_length]
    rw [Fin.ext_iff]; omega
  rw [h1, h2, flagOr_spec]
  by_cases a : l = i <;> by_cases b : l = j <;> simp [a, b, sel, flag]

theorem zerosE_run (env : Bits) (h : K0.outer.outer.run env = un (v+2)) :
    zerosE.run env = bankBits (∅ : Finset (Fin (v+2))) := by
  rw [zerosE, map_run, h, un_length]
  simp only [bankBits, Expr.run, Finset.notMem_empty, decide_false]
  rw [flatMap_range_fin, List.map_eq_flatMap]
  apply List.flatMap_congr
  intro l _
  rfl

theorem banBanksE_run : banBanksE.run (top v A) =
    (banL v A).flatMap (fun z => bankBits {z.1, z.2} ++ bankBits (∅ : Finset (Fin (v+2)))) := by
  have hcell : ∀ i j : Fin (v+2), (Expr.select bannedE (.lit []) (pairBankE.append zerosE)).run
      (pairB (pairB (top v A) (un i.val)) (un j.val)) =
      if i.val < j.val ∧ ¬ Ok v A i j then bankBits {i, j} ++ bankBits (∅ : Finset (Fin (v+2))) else [] := by
    intro i j
    rw [run_select]
    have ht := bannedE_truth v A i.val j.val i.isLt j.isLt
    simp only [Fin.eta] at ht
    by_cases h : i.val < j.val ∧ ¬ Ok v A i j
    · rw [if_pos (ht.mpr h), if_pos h]
      simp only [Expr.run]
      rw [pairBankE_run, zerosE_run v _ (by simp only [Expr.run, unpairB_pairB, K0_run])]
    · rw [if_neg (fun t => h (ht.mp t)), if_neg h]
      rfl
  have len : ∀ i j, i < v+2 → j < v+2 → ((Expr.select bannedE (.lit []) (pairBankE.append zerosE)).run
      (pairB (pairB (top v A) (un i)) (un j))).length ≤ 2 * (v+2) := by
    intro i j hi hj
    have := hcell ⟨i, hi⟩ ⟨j, hj⟩
    rw [show (⟨i, hi⟩ : Fin (v+2)).val = i from rfl, show (⟨j, hj⟩ : Fin (v+2)).val = j from rfl] at this
    rw [this]
    split_ifs
    · simp [bankBits]; omega
    · simp
  rw [banBanksE, map2_run _ _ K0 _ (top v A) (v+2) (K0_run v A)]
  · rw [cells_banned v A (fun z => bankBits {z.1, z.2} ++ bankBits (∅ : Finset (Fin (v+2)))) _ hcell]
  · intro i j hi hj
    have h1 := len i j hi hj
    have h2 : ((K0.outer.append K0.outer).run (pairB (top v A) (un i))).length = 2*(v+2) := by
      simp only [Expr.run, unpairB_pairB, K0_run, List.length_append, un_length]; ring
    rw [h2]; exact h1
  · intro i hi
    simp only [Expr.run, K0_run, mulU, un_length, List.length_append]
    calc ((List.range (v+2)).flatMap (fun j => (Expr.select bannedE (.lit []) (pairBankE.append zerosE)).run
          (pairB (pairB (top v A) (un i)) (un j)))).length
        ≤ (List.range (v+2)).length * (2 * (v+2)) :=
          length_flatMap_le _ _ _ (fun j hj => len i j hi (List.mem_range.mp hj))
      _ = (v+2) * ((v+2) + (v+2)) := by simp; ring

theorem reverseQ_spec :
    reverseQ (rawHeader v ++ (pairsL v).map (fun z => A z.1 z.2)) =
      rawHeader ((v+2+1)/2) ++ rawHeader (v+2) ++ rawHeader 0 ++ rawHeader (banL v A).length ++
        (banL v A).flatMap (fun z => bankBits {z.1, z.2} ++ bankBits (∅ : Finset (Fin (v+2)))) := by
  have e : reverseQ (rawHeader v ++ (pairsL v).map (fun z => A z.1 z.2)) = reverseQE.run (top v A) := rfl
  rw [e, reverseQE]
  simp only [Expr.run]
  rw [targetE_run, K0_run, banLenE_run, banBanksE_run]
  simp only [rawHeader, un, List.append_assoc, List.replicate_zero, List.nil_append, List.cons_append,
    List.singleton_append]

end spec

end PEqualNP.Outside.L_meta_32581_aux.RevQ

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section defs

variable {n : ℕ} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

def allowed (i j : Fin n) : Prop := i ≠ j ∧ ∀ z ∈ neg, ¬ (i ∈ z.1 ∧ j ∈ z.1) ∧ ¬ (i ∈ z.2 ∧ j ∈ z.2)

def forcedWith (a b : Fin n) : Prop := a ≠ b ∧ ({a, b} : Finset (Fin n)) ∈ pos

def forced (a : Fin n) : Prop := ∃ b, forcedWith pos a b

def hasPosPair (S : Finset (Fin n)) : Prop := ∃ a b, forcedWith pos a b ∧ a ∈ S ∧ b ∈ S

def active (r : Fin pos.length) : Prop :=
  pos[r].card = 3 ∧ (∀ q : Fin pos.length, q < r → pos[q] ≠ pos[r]) ∧ ¬ hasPosPair pos pos[r]

def partner (r q : Fin pos.length) : Prop :=
  active pos r ∧ active pos q ∧ r ≠ q ∧ (pos[r] ∩ pos[q]).card = 2

def holder (r : Fin pos.length) : Prop := ∃ q, r < q ∧ partner pos r q

def second (r : Fin pos.length) : Prop := ∃ q, q < r ∧ partner pos r q

def single (r : Fin pos.length) : Prop := active pos r ∧ ¬ holder pos r ∧ ¬ second pos r

def Dlock (a : Fin n) : Prop := ∃ r q, r < q ∧ partner pos r q ∧ a ∈ pos[r] ∩ pos[q]

def blockEdge (i j : Fin n) : Prop := ∃ r q, r < q ∧ partner pos r q ∧
  ((i ∈ pos[r] ∩ pos[q] ∧ j ∈ (pos[r] ∪ pos[q]) \ (pos[r] ∩ pos[q])) ∨
   (j ∈ pos[r] ∩ pos[q] ∧ i ∈ (pos[r] ∪ pos[q]) \ (pos[r] ∩ pos[q])))

def insideActive (i j : Fin n) : Prop := ∃ r, active pos r ∧ i ∈ pos[r] ∧ j ∈ pos[r]

def nameEdge (i j : Fin n) : Prop :=
  allowed neg i j ∧ (forced pos i → forcedWith pos i j) ∧ (forced pos j → forcedWith pos j i) ∧
  (Dlock pos i → blockEdge pos i j) ∧ (Dlock pos j → blockEdge pos i j) ∧
  (insideActive pos i j → blockEdge pos i j)

def rank (S : Finset (Fin n)) (z : Fin n) : ℕ := (S.filter (· < z)).card

def bit (r : Fin pos.length) (a b : ℕ) : Prop :=
  ∃ x ∈ pos[r], ∃ y ∈ pos[r], rank pos[r] x = a ∧ rank pos[r] y = b ∧ allowed neg x y

def tab (c : Bool) (b01 b02 b12 : Bool) (k : ℕ) : Bool :=
  match c, b01, b02, b12 with
  | false, true, true, true => k == 0 || k == 1
  | false, false, true, true => k == 0 || k == 1
  | false, true, false, true => k == 0 || k == 2
  | false, true, true, false => k == 1 || k == 2
  | false, true, false, false => k == 0
  | false, false, true, false => k == 0
  | false, false, false, true => k == 1
  | false, false, false, false => false
  | true, true, true, true => k == 1 || k == 2
  | true, false, true, true => k == 2
  | true, true, false, true => k == 1
  | true, true, true, false => k == 0
  | true, true, false, false => k == 1
  | true, false, true, false => k == 2
  | true, false, false, true => k == 2
  | true, false, false, false => false

def selAdj (r : Fin pos.length) (c : Bool) (z : Fin n) : Prop :=
  ¬ forced pos z ∧ z ∈ pos[r] ∧
  ((single pos r ∧ ∃ b01 b02 b12 : Bool,
      (b01 = true ↔ bit pos neg r 0 1) ∧ (b02 = true ↔ bit pos neg r 0 2) ∧
      (b12 = true ↔ bit pos neg r 1 2) ∧ tab c b01 b02 b12 (rank pos[r] z) = true) ∨
   (∃ q, r < q ∧ partner pos r q ∧ z ∈ pos[r] ∩ pos[q] ∧
      rank (pos[r] ∩ pos[q]) z = (if c then 1 else 0) ∧
      ∃ x ∈ pos[r] ∩ pos[q], ∃ y ∈ pos[r] ∩ pos[q], allowed neg x y))

def selPair (r : Fin pos.length) : Prop := ¬ single pos r

def dumEdge (z : Fin n) : Prop := ¬ forced pos z ∧ ¬ Dlock pos z

def feasible (s : ℕ) : Prop :=
  (∀ R ∈ pos, 2 ≤ R.card) ∧ (∀ z ∈ neg, Disjoint z.1 z.2) ∧ 2 * s ≤ n ∧
  ∀ a b c, forcedWith pos a b → forcedWith pos a c → b = c

def adjN (a b : ℕ) : Prop :=
  if hb : b < n then ∃ ha : a < n, nameEdge pos neg ⟨a, ha⟩ ⟨b, hb⟩
  else if hu : b < n + pos.length then ∃ ha : a < n, selAdj pos neg ⟨b - n, by omega⟩ false ⟨a, ha⟩
  else if hv : b < n + 2 * pos.length then
    (∃ ha : a < n, selAdj pos neg ⟨b - n - pos.length, by omega⟩ true ⟨a, ha⟩) ∨
    (a + pos.length = b ∧ selPair pos ⟨b - n - pos.length, by omega⟩)
  else ∃ ha : a < n, dumEdge pos ⟨a, ha⟩

end defs

section basic

variable {n : ℕ} {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))}

theorem allowed_symm {i j : Fin n} (h : allowed neg i j) : allowed neg j i :=
  ⟨h.1.symm, fun z hz => ⟨fun h' => (h.2 z hz).1 ⟨h'.2, h'.1⟩, fun h' => (h.2 z hz).2 ⟨h'.2, h'.1⟩⟩⟩

theorem rank_lt_of_lt {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hxy : x < y) :
    rank S x < rank S y := by
  unfold rank
  apply Finset.card_lt_card
  refine ⟨fun w hw => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, lt_trans hw.2 hxy⟩
  · have := h (Finset.mem_filter.mpr ⟨hx, hxy⟩)
    simp at this

theorem rank_inj {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (h : rank S x = rank S y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (rank_lt_of_lt hx hxy).ne
  · exact hxy
  · exact absurd h (rank_lt_of_lt hy hxy).ne'

theorem rank_lt_card {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) : rank S x < S.card := by
  unfold rank
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h hx
  simp at this

end basic

def pairBit (b01 b02 b12 : Bool) (i j : ℕ) : Bool :=
  (i == 0 && j == 1 && b01) || (i == 1 && j == 0 && b01) || (i == 0 && j == 2 && b02) ||
  (i == 2 && j == 0 && b02) || (i == 1 && j == 2 && b12) || (i == 2 && j == 1 && b12)

theorem tab_sound : ∀ (b01 b02 b12 : Bool) (i j : Fin 3), tab false b01 b02 b12 i = true →
    tab true b01 b02 b12 j = true → i ≠ j → pairBit b01 b02 b12 i j = true := by decide

theorem tab_exact : ∀ (b01 b02 b12 : Bool) (i j : Fin 3), i ≠ j → pairBit b01 b02 b12 i j = true →
    ((tab false b01 b02 b12 i && tab true b01 b02 b12 j) ||
      (tab false b01 b02 b12 j && tab true b01 b02 b12 i)) = true ∧
    ((tab false b01 b02 b12 i && tab true b01 b02 b12 j) &&
      (tab false b01 b02 b12 j && tab true b01 b02 b12 i)) = false := by decide

theorem tab_lt3 : ∀ (c b01 b02 b12 : Bool) (k : ℕ), tab c b01 b02 b12 k = true → k < 3 := by
  intro c b01 b02 b12 k h
  by_contra hk
  have h0 : (k == 0) = false := by simp; omega
  have h1 : (k == 1) = false := by simp; omega
  have h2 : (k == 2) = false := by simp; omega
  cases c <;> cases b01 <;> cases b02 <;> cases b12 <;> simp_all [tab]

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section perf

variable {n : ℕ} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) (t : ℕ)

structure PM (P : ℕ → ℕ) : Prop where
  inv : ∀ a, a < n + 2 * pos.length + t → P (P a) = a
  lt : ∀ a, a < n + 2 * pos.length + t → P a < n + 2 * pos.length + t
  ne : ∀ a, a < n + 2 * pos.length + t → P a ≠ a
  edge : ∀ a, a < n + 2 * pos.length + t → a < P a → adjN pos neg a (P a)

variable {pos neg t}

theorem adj_dummy {a b : ℕ} (hb : n + 2 * pos.length ≤ b) (h : adjN pos neg a b) :
    ∃ ha : a < n, dumEdge pos ⟨a, ha⟩ := by
  unfold adjN at h
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
  exact h

theorem adj_u {a b : ℕ} (hb1 : n ≤ b) (hb2 : b < n + pos.length) (h : adjN pos neg a b) :
    ∃ ha : a < n, selAdj pos neg ⟨b - n, by omega⟩ false ⟨a, ha⟩ := by
  unfold adjN at h
  rw [dif_neg (by omega), dif_pos hb2] at h
  exact h

theorem adj_v {a b : ℕ} (hb1 : n + pos.length ≤ b) (hb2 : b < n + 2 * pos.length) (h : adjN pos neg a b) :
    (∃ ha : a < n, selAdj pos neg ⟨b - n - pos.length, by omega⟩ true ⟨a, ha⟩) ∨
    (a + pos.length = b ∧ selPair pos ⟨b - n - pos.length, by omega⟩) := by
  unfold adjN at h
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos hb2] at h
  exact h

theorem adj_name {a b : ℕ} (hb : b < n) (h : adjN pos neg a b) :
    ∃ ha : a < n, nameEdge pos neg ⟨a, ha⟩ ⟨b, hb⟩ := by
  unfold adjN at h
  rw [dif_pos hb] at h
  exact h

variable {P : ℕ → ℕ} (hP : PM pos neg t P)
include hP

theorem edge_at (a : ℕ) (ha : a < n + 2 * pos.length + t) :
    adjN pos neg (min a (P a)) (max a (P a)) := by
  rcases lt_or_gt_of_ne (hP.ne a ha).symm with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact hP.edge a ha h
  · rw [min_eq_right h.le, max_eq_left h.le]
    have hb := hP.lt a ha
    have := hP.edge (P a) hb (by rw [hP.inv a ha]; exact h)
    rwa [hP.inv a ha] at this

theorem dummy_mate (d : ℕ) (h1 : n + 2 * pos.length ≤ d) (h2 : d < n + 2 * pos.length + t) :
    ∃ hz : P d < n, dumEdge pos ⟨P d, hz⟩ := by
  have e := edge_at hP d h2
  rcases lt_or_gt_of_ne (hP.ne d h2).symm with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at e
    obtain ⟨ha, -⟩ := adj_dummy (by omega) e
    omega
  · rw [min_eq_right h.le, max_eq_left h.le] at e
    exact adj_dummy h1 e

theorem u_mate (r : ℕ) (hr : r < pos.length) :
    (∃ hz : P (n + r) < n, selAdj pos neg ⟨r, hr⟩ false ⟨P (n + r), hz⟩) ∨
    (P (n + r) = n + pos.length + r ∧ selPair pos ⟨r, hr⟩) := by
  have hlt : n + r < n + 2 * pos.length + t := by omega
  have e := edge_at hP (n + r) hlt
  have hb := hP.lt (n + r) hlt
  rcases lt_or_gt_of_ne (hP.ne (n + r) hlt).symm with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at e
    by_cases h1 : P (n + r) < n + pos.length
    · obtain ⟨ha, -⟩ := adj_u (by omega) h1 e; omega
    · by_cases h2 : P (n + r) < n + 2 * pos.length
      · rcases adj_v (by omega) h2 e with ⟨ha, -⟩ | ⟨he, hs⟩
        · omega
        · right
          refine ⟨by omega, ?_⟩
          have : (⟨P (n + r) - n - pos.length, by omega⟩ : Fin pos.length) = ⟨r, hr⟩ := Fin.ext (by simp; omega)
          rwa [this] at hs
      · obtain ⟨ha, -⟩ := adj_dummy (by omega) e; omega
  · rw [min_eq_right h.le, max_eq_left h.le] at e
    left
    obtain ⟨ha, hs⟩ := adj_u (by omega) (by omega) e
    refine ⟨ha, ?_⟩
    have : (⟨n + r - n, by omega⟩ : Fin pos.length) = ⟨r, hr⟩ := Fin.ext (by simp)
    rwa [this] at hs

theorem v_mate (r : ℕ) (hr : r < pos.length) :
    (∃ hz : P (n + pos.length + r) < n, selAdj pos neg ⟨r, hr⟩ true ⟨P (n + pos.length + r), hz⟩) ∨
    (P (n + pos.length + r) = n + r ∧ selPair pos ⟨r, hr⟩) := by
  have hlt : n + pos.length + r < n + 2 * pos.length + t := by omega
  rcases u_mate hP r hr with ⟨hz, hs⟩ | ⟨he, hs⟩
  ·
    have e := edge_at hP (n + pos.length + r) hlt
    have hb := hP.lt _ hlt
    rcases lt_or_gt_of_ne (hP.ne _ hlt).symm with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at e
      by_cases h2 : P (n + pos.length + r) < n + 2 * pos.length
      · rcases adj_v (by omega) h2 e with ⟨ha, -⟩ | ⟨he, -⟩
        · omega
        · omega
      · obtain ⟨ha, -⟩ := adj_dummy (by omega) e; omega
    · rw [min_eq_right h.le, max_eq_left h.le] at e
      rcases adj_v (by omega) (by omega) e with ⟨ha, hs'⟩ | ⟨he', -⟩
      · left
        refine ⟨ha, ?_⟩
        have : (⟨n + pos.length + r - n - pos.length, by omega⟩ : Fin pos.length) = ⟨r, hr⟩ :=
          Fin.ext (by simp; omega)
        rwa [this] at hs'
      ·
        exfalso
        have hv : P (n + pos.length + r) = n + r := by omega
        have := hP.inv (n + pos.length + r) hlt
        rw [hv] at this
        omega
  · right
    refine ⟨?_, hs⟩
    have := hP.inv (n + r) (by omega)
    rw [he] at this
    exact this

def nameOf (n L : ℕ) (P : ℕ → ℕ) (z : ℕ) : ℕ :=
  if P z < n then P z
  else if P z < n + L then P (P z + L)
  else if P z < n + 2 * L then P (P z - L)
  else z

theorem via_u (z : ℕ) (hz : z < n) (h1 : n ≤ P z) (h2 : P z < n + pos.length) :
    P (P z + pos.length) < n ∧ P (P (P z + pos.length)) = P z + pos.length := by
  have hzk : z < n + 2 * pos.length + t := by omega
  set r := P z - n with hr
  have hrl : r < pos.length := by omega
  have hu : n + r = P z := by omega
  have hv : P z + pos.length = n + pos.length + r := by omega
  have hPu : P (n + r) = z := by rw [hu]; exact hP.inv z hzk
  rcases v_mate hP r hrl with ⟨hw, -⟩ | ⟨he, -⟩
  · refine ⟨by rw [hv]; exact hw, ?_⟩
    rw [hv]; exact hP.inv _ (by omega)
  · exfalso
    have := hP.inv (n + pos.length + r) (by omega)
    rw [he, hPu] at this
    omega

theorem via_v (z : ℕ) (hz : z < n) (h1 : n + pos.length ≤ P z) (h2 : P z < n + 2 * pos.length) :
    P (P z - pos.length) < n ∧ P (P (P z - pos.length)) = P z - pos.length := by
  have hzk : z < n + 2 * pos.length + t := by omega
  set r := P z - n - pos.length with hr
  have hrl : r < pos.length := by omega
  have hu : P z - pos.length = n + r := by omega
  have hv : n + pos.length + r = P z := by omega
  have hPv : P (n + pos.length + r) = z := by rw [hv]; exact hP.inv z hzk
  rcases u_mate hP r hrl with ⟨hw, -⟩ | ⟨he, -⟩
  · refine ⟨by rw [hu]; exact hw, ?_⟩
    rw [hu]; exact hP.inv _ (by omega)
  · exfalso
    have := hP.inv (n + r) (by omega)
    rw [he, hPv] at this
    omega

theorem nameOf_lt (z : ℕ) (hz : z < n) : nameOf n pos.length P z < n := by
  unfold nameOf
  split_ifs with h1 h2 h3
  · exact h1
  · exact (via_u hP z hz (by omega) h2).1
  · exact (via_v hP z hz (by omega) h3).1
  · exact hz

theorem nameOf_inv (z : ℕ) (hz : z < n) : nameOf n pos.length P (nameOf n pos.length P z) = z := by
  have hzk : z < n + 2 * pos.length + t := by omega
  by_cases h1 : P z < n
  · have e1 : nameOf n pos.length P z = P z := by simp [nameOf, h1]
    rw [e1]
    have : P (P z) = z := hP.inv z hzk
    simp [nameOf, this, hz]
  · by_cases h2 : P z < n + pos.length
    · obtain ⟨hw, hPw⟩ := via_u hP z hz (by omega) h2
      have e1 : nameOf n pos.length P z = P (P z + pos.length) := by simp [nameOf, h1, h2]
      rw [e1]
      have nw : ¬ P (P (P z + pos.length)) < n := by rw [hPw]; omega
      have nw2 : ¬ P (P (P z + pos.length)) < n + pos.length := by rw [hPw]; omega
      have nw3 : P (P (P z + pos.length)) < n + 2 * pos.length := by rw [hPw]; omega
      simp only [nameOf, nw, nw2, nw3, if_false, if_true]
      rw [hPw, Nat.add_sub_cancel]
      exact hP.inv z hzk
    · by_cases h3 : P z < n + 2 * pos.length
      · obtain ⟨hw, hPw⟩ := via_v hP z hz (by omega) h3
        have e1 : nameOf n pos.length P z = P (P z - pos.length) := by simp [nameOf, h1, h2, h3]
        rw [e1]
        have nw : ¬ P (P (P z - pos.length)) < n := by rw [hPw]; omega
        have nw2 : P (P (P z - pos.length)) < n + pos.length := by rw [hPw]; omega
        simp only [nameOf, nw, nw2, if_false, if_true]
        rw [hPw, Nat.sub_add_cancel (by omega)]
        exact hP.inv z hzk
      · simp [nameOf, h1, h2, h3]

theorem nameOf_fix (z : ℕ) (hz : z < n) :
    nameOf n pos.length P z = z ↔ n + 2 * pos.length ≤ P z := by
  have hzk : z < n + 2 * pos.length + t := by omega
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    by_cases h1 : P z < n
    · have : nameOf n pos.length P z = P z := by simp [nameOf, h1]
      exact hP.ne z hzk (this ▸ h)
    · by_cases h2 : P z < n + pos.length
      · have e1 : nameOf n pos.length P z = P (P z + pos.length) := by simp [nameOf, h1, h2]
        have hPw := (via_u hP z hz (by omega) h2).2
        rw [e1] at h
        rw [h] at hPw
        omega
      · have e1 : nameOf n pos.length P z = P (P z - pos.length) := by simp [nameOf, h1, h2, hlt]
        have hPw := (via_v hP z hz (by omega) hlt).2
        rw [e1] at h
        rw [h] at hPw
        omega
  · intro h
    have h1 : ¬ P z < n := by omega
    have h2 : ¬ P z < n + pos.length := by omega
    have h3 : ¬ P z < n + 2 * pos.length := by omega
    simp [nameOf, h1, h2, h3]

end perf

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section valid

variable {n : ℕ} {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))}

def Deg (pos : List (Finset (Fin n))) : Prop :=
  ∀ i : Fin n, (pos.toFinset.filter (fun R => R.card = 3 ∧ i ∈ R)).card ≤ 2

theorem active_distinct {r q : Fin pos.length} (hr : active pos r) (hq : active pos q) (h : r ≠ q) :
    pos[r] ≠ pos[q] := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact hq.2.1 r h'
  · exact (hr.2.1 q h').symm

theorem two_two_meet {A B C : Finset (Fin n)} (hA : A ⊆ C) (hB : B ⊆ C) (hC : C.card = 3)
    (ha : A.card = 2) (hb : B.card = 2) : (A ∩ B).Nonempty := by
  rw [← Finset.card_pos]
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ 3 := hC ▸ Finset.card_le_card (Finset.union_subset hA hB)
  omega

theorem partner_unique (hd : Deg pos) {r q q' : Fin pos.length} (h : partner pos r q)
    (h' : partner pos r q') : q = q' := by
  by_contra hne
  obtain ⟨c, hc⟩ := two_two_meet (Finset.inter_subset_left) (Finset.inter_subset_left) h.1.1 h.2.2.2 h'.2.2.2
  simp only [Finset.mem_inter] at hc
  have d1 := active_distinct h.1 h.2.1 h.2.2.1
  have d2 := active_distinct h'.1 h'.2.1 h'.2.2.1
  have d3 := active_distinct h.2.1 h'.2.1 hne
  have sub : ({pos[r], pos[q], pos[q']} : Finset (Finset (Fin n))) ⊆
      pos.toFinset.filter (fun R => R.card = 3 ∧ c ∈ R) := by
    intro R hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    simp only [Finset.mem_filter, List.mem_toFinset]
    rcases hR with rfl | rfl | rfl
    · exact ⟨List.getElem_mem _, h.1.1, hc.1.1⟩
    · exact ⟨List.getElem_mem _, h.2.1.1, hc.1.2⟩
    · exact ⟨List.getElem_mem _, h'.2.1.1, hc.2.2⟩
  have card3 : ({pos[r], pos[q], pos[q']} : Finset (Finset (Fin n))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair d3]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨d1, d2⟩
  have := Finset.card_le_card sub
  have := hd c
  omega

theorem sel_allowed (hd : Deg pos) {r : Fin pos.length} {z w : Fin n}
    (hz : selAdj pos neg r false z) (hw : selAdj pos neg r true w) (hzw : z ≠ w) : allowed neg z w := by
  obtain ⟨-, hzR, hz'⟩ := hz
  obtain ⟨-, hwR, hw'⟩ := hw
  rcases hz' with ⟨hs, b01, b02, b12, e01, e02, e12, ht⟩ | ⟨q, hrq, hp, hzS, hrank, x, hx, y, hy, hxy⟩
  · rcases hw' with ⟨-, c01, c02, c12, f01, f02, f12, ht'⟩ | ⟨q', hrq', hp', -⟩
    · have g01 : c01 = b01 := Bool.eq_iff_iff.mpr (f01.trans e01.symm)
      have g02 : c02 = b02 := Bool.eq_iff_iff.mpr (f02.trans e02.symm)
      have g12 : c12 = b12 := Bool.eq_iff_iff.mpr (f12.trans e12.symm)
      subst g01 g02 g12
      have hi := tab_lt3 _ _ _ _ _ ht
      have hj := tab_lt3 _ _ _ _ _ ht'
      have hij : rank pos[r] z ≠ rank pos[r] w := fun e => hzw (rank_inj hzR hwR e)
      have pb := tab_sound c01 c02 c12 ⟨_, hi⟩ ⟨_, hj⟩ ht ht' (fun e => hij (congrArg Fin.val e))
      simp only [pairBit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at pb
      have get : ∀ a b, bit pos neg r a b → rank pos[r] z = a → rank pos[r] w = b → allowed neg z w := by
        rintro a b ⟨x, hx, y, hy, rx, ry, hal⟩ hza hwb
        have ex : x = z := rank_inj hx hzR (rx.trans hza.symm)
        have ey : y = w := rank_inj hy hwR (ry.trans hwb.symm)
        rw [← ex, ← ey]; exact hal
      have get' : ∀ a b, bit pos neg r a b → rank pos[r] w = a → rank pos[r] z = b → allowed neg z w :=
        fun a b hb h1 h2 => by
          obtain ⟨x, hx, y, hy, rx, ry, hal⟩ := hb
          have ex : x = w := rank_inj hx hwR (rx.trans h1.symm)
          have ey : y = z := rank_inj hy hzR (ry.trans h2.symm)
          rw [← ex, ← ey]; exact allowed_symm hal
      rcases pb with ((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
          ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
      · exact get 0 1 (e01.mp h3) h1 h2
      · exact get' 0 1 (e01.mp h3) h2 h1
      · exact get 0 2 (e02.mp h3) h1 h2
      · exact get' 0 2 (e02.mp h3) h2 h1
      · exact get 1 2 (e12.mp h3) h1 h2
      · exact get' 1 2 (e12.mp h3) h2 h1
    · exact absurd ⟨q', hrq', hp'⟩ hs.2.1
  · rcases hw' with ⟨hs', -⟩ | ⟨q', hrq', hp', hwS, hrank', -⟩
    · exact absurd ⟨q, hrq, hp⟩ hs'.2.1
    · have eq := partner_unique hd hp hp'
      subst eq
      have hS : pos[r] ∩ pos[q] = {z, w} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hzS
          · exact hwS
        · rw [hp.2.2.2, Finset.card_pair hzw]
      rw [hS] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy.1
      · exact hxy
      · exact allowed_symm hxy
      · exact absurd rfl hxy.1

variable {t : ℕ} {P : ℕ → ℕ}

theorem nameOf_allowed (hd : Deg pos) (hP : PM pos neg t P) (z : ℕ) (hz : z < n)
    (hne : nameOf n pos.length P z ≠ z) :
    allowed neg ⟨z, hz⟩ ⟨nameOf n pos.length P z, nameOf_lt hP z hz⟩ := by
  have hzk : z < n + 2 * pos.length + t := by omega
  by_cases h1 : P z < n
  · have e1 : nameOf n pos.length P z = P z := by simp [nameOf, h1]
    simp only [e1]
    have e := edge_at hP z hzk
    rcases lt_or_gt_of_ne (hP.ne z hzk).symm with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at e
      obtain ⟨ha, hn⟩ := adj_name h1 e
      exact hn.1
    · rw [min_eq_right h.le, max_eq_left h.le] at e
      obtain ⟨ha, hn⟩ := adj_name hz e
      exact allowed_symm hn.1
  · by_cases h2 : P z < n + pos.length
    · set r := P z - n with hr
      have hrl : r < pos.length := by omega
      have hu : n + r = P z := by omega
      have e1 : nameOf n pos.length P z = P (n + pos.length + r) := by
        simp only [nameOf, h1, h2, if_false, if_true]; congr 1; omega
      simp only [e1] at hne ⊢
      have hPu : P (n + r) = z := by rw [hu]; exact hP.inv z hzk
      rcases u_mate hP r hrl with ⟨hw1, hs1⟩ | ⟨he, -⟩
      · rcases v_mate hP r hrl with ⟨hw2, hs2⟩ | ⟨he, -⟩
        · simp only [hPu] at hs1
          exact sel_allowed hd hs1 hs2 (fun e => hne (congrArg Fin.val e).symm)
        · exfalso
          have := hP.inv (n + pos.length + r) (by omega)
          rw [he, hPu] at this; omega
      · rw [hPu] at he; omega
    · by_cases h3 : P z < n + 2 * pos.length
      · set r := P z - n - pos.length with hr
        have hrl : r < pos.length := by omega
        have hv : n + pos.length + r = P z := by omega
        have e1 : nameOf n pos.length P z = P (n + r) := by
          simp only [nameOf, h1, h2, h3, if_false, if_true]; congr 1; omega
        simp only [e1] at hne ⊢
        have hPv : P (n + pos.length + r) = z := by rw [hv]; exact hP.inv z hzk
        rcases v_mate hP r hrl with ⟨hw2, hs2⟩ | ⟨he, -⟩
        · rcases u_mate hP r hrl with ⟨hw1, hs1⟩ | ⟨he, -⟩
          · simp only [hPv] at hs2
            exact allowed_symm (sel_allowed hd hs1 hs2 (fun e => hne (congrArg Fin.val e)))
          · exfalso
            have := hP.inv (n + r) (by omega)
            rw [he, hPv] at this; omega
        · rw [hPv] at he; omega
      · exact absurd (by simp [nameOf, h1, h2, h3]) hne

theorem name_cases (hP : PM pos neg t P) (z : ℕ) (hz : z < n) :
    (∃ hw : P z < n, nameEdge pos neg ⟨min z (P z), by omega⟩ ⟨max z (P z), by omega⟩) ∨
    (∃ hr : P z - n < pos.length, n ≤ P z ∧ P z < n + pos.length ∧
      selAdj pos neg ⟨P z - n, hr⟩ false ⟨z, hz⟩) ∨
    (∃ hr : P z - n - pos.length < pos.length, n + pos.length ≤ P z ∧ P z < n + 2 * pos.length ∧
      selAdj pos neg ⟨P z - n - pos.length, hr⟩ true ⟨z, hz⟩) ∨
    (n + 2 * pos.length ≤ P z ∧ dumEdge pos ⟨z, hz⟩) := by
  have hzk : z < n + 2 * pos.length + t := by omega
  have e := edge_at hP z hzk
  by_cases h1 : P z < n
  · left
    refine ⟨h1, ?_⟩
    have hmax : max z (P z) < n := max_lt hz h1
    obtain ⟨_, hn⟩ := adj_name hmax e
    exact hn
  · have hlt : z < P z := by omega
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at e
    by_cases h2 : P z < n + pos.length
    · right; left
      obtain ⟨_, hs⟩ := adj_u (by omega) h2 e
      exact ⟨by omega, by omega, h2, hs⟩
    · by_cases h3 : P z < n + 2 * pos.length
      · right; right; left
        rcases adj_v (by omega) h3 e with ⟨_, hs⟩ | ⟨he, _⟩
        · exact ⟨by omega, by omega, h3, hs⟩
        · omega
      · right; right; right
        obtain ⟨_, hd⟩ := adj_dummy (by omega) e
        exact ⟨by omega, hd⟩

theorem forced_mate (hP : PM pos neg t P) (z : ℕ) (hz : z < n) (hf : forced pos ⟨z, hz⟩) :
    ∃ hw : P z < n, forcedWith pos ⟨z, hz⟩ ⟨P z, hw⟩ := by
  rcases name_cases hP z hz with ⟨hw, hn⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, hd⟩
  · refine ⟨hw, ?_⟩
    rcases le_total z (P z) with h | h
    · have e1 : (⟨min z (P z), by omega⟩ : Fin n) = ⟨z, hz⟩ := Fin.ext (min_eq_left h)
      have e2 : (⟨max z (P z), by omega⟩ : Fin n) = ⟨P z, hw⟩ := Fin.ext (max_eq_right h)
      rw [e1, e2] at hn
      exact hn.2.1 hf
    · have e1 : (⟨min z (P z), by omega⟩ : Fin n) = ⟨P z, hw⟩ := Fin.ext (min_eq_right h)
      have e2 : (⟨max z (P z), by omega⟩ : Fin n) = ⟨z, hz⟩ := Fin.ext (max_eq_left h)
      rw [e1, e2] at hn
      exact hn.2.2.1 hf
  · exact absurd hf hs.1
  · exact absurd hf hs.1
  · exact absurd hf hd.1

theorem dummy_count (hP : PM pos neg t P) :
    ((Finset.range n).filter (fun z => n + 2 * pos.length ≤ P z)).card = t := by
  have hI : (Finset.Ico (n + 2 * pos.length) (n + 2 * pos.length + t)).card = t := by simp
  rw [← hI]
  symm
  refine Finset.card_bij (fun d _ => P d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_Ico] at hd
    obtain ⟨hz, -⟩ := dummy_mate hP d hd.1 hd.2
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hz, ?_⟩
    rw [hP.inv d hd.2]; exact hd.1
  · intro a ha b hb h
    simp only [Finset.mem_Ico] at ha hb
    have := congrArg P h
    rwa [hP.inv a ha.2, hP.inv b hb.2] at this
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz
    refine ⟨P z, ?_, hP.inv z (by omega)⟩
    simp only [Finset.mem_Ico]
    exact ⟨hz.2, hP.lt z (by omega)⟩

theorem single_hit (hP : PM pos neg t P) (r : Fin pos.length) (hs : single pos r) :
    ∃ z w : ℕ, ∃ hz : z < n, ∃ hw : w < n, (⟨z, hz⟩ : Fin n) ∈ pos[r] ∧ (⟨w, hw⟩ : Fin n) ∈ pos[r] ∧
      z ≠ w ∧ nameOf n pos.length P z = w := by
  rcases u_mate hP r.val r.isLt with ⟨hz, hsz⟩ | ⟨-, hp⟩
  · rcases v_mate hP r.val r.isLt with ⟨hw, hsw⟩ | ⟨-, hp⟩
    · have hzk : n + r.val < n + 2 * pos.length + t := by omega
      have hwk : n + pos.length + r.val < n + 2 * pos.length + t := by omega
      have iz := hP.inv (n + r.val) hzk
      have iw := hP.inv (n + pos.length + r.val) hwk
      refine ⟨P (n + r.val), P (n + pos.length + r.val), hz, hw, hsz.2.1, hsw.2.1, ?_, ?_⟩
      · intro e
        have := congrArg P e
        rw [iz, iw] at this; omega
      · have h1 : ¬ P (P (n + r.val)) < n := by rw [iz]; omega
        have h2 : P (P (n + r.val)) < n + pos.length := by rw [iz]; omega
        have e1 : nameOf n pos.length P (P (n + r.val)) = P (P (P (n + r.val)) + pos.length) := by
          simp only [nameOf, h1, h2, if_false, if_true]
        rw [e1, iz, Nat.add_right_comm]
    · exact absurd hs hp
  · exact absurd hs hp

theorem in_block_rows (hd : Deg pos) {r q r' : Fin pos.length} (hp : partner pos r q)
    {a : Fin n} (ha : a ∈ pos[r] ∩ pos[q]) (hr' : active pos r') (har : a ∈ pos[r']) : r' = r ∨ r' = q := by
  by_contra hne
  push_neg at hne
  have d1 := active_distinct hp.1 hp.2.1 hp.2.2.1
  have d2 := active_distinct hp.1 hr' hne.1.symm
  have d3 := active_distinct hp.2.1 hr' hne.2.symm
  simp only [Finset.mem_inter] at ha
  have sub : ({pos[r], pos[q], pos[r']} : Finset (Finset (Fin n))) ⊆
      pos.toFinset.filter (fun R => R.card = 3 ∧ a ∈ R) := by
    intro R hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    simp only [Finset.mem_filter, List.mem_toFinset]
    rcases hR with rfl | rfl | rfl
    · exact ⟨List.getElem_mem _, hp.1.1, ha.1⟩
    · exact ⟨List.getElem_mem _, hp.2.1.1, ha.2⟩
    · exact ⟨List.getElem_mem _, hr'.1, har⟩
  have card3 : ({pos[r], pos[q], pos[r']} : Finset (Finset (Fin n))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair d3]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨d1, d2⟩
  have := Finset.card_le_card sub
  have := hd a
  omega

theorem blockEdge_symm {i j : Fin n} (h : blockEdge pos i j) : blockEdge pos j i := by
  obtain ⟨r, q, hrq, hp, hc⟩ := h
  exact ⟨r, q, hrq, hp, hc.symm⟩

theorem partner_symm {r q : Fin pos.length} (h : partner pos r q) : partner pos q r :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Finset.inter_comm]; exact h.2.2.2⟩

theorem block_mate (hd : Deg pos) (hP : PM pos neg t P) {r q : Fin pos.length} (hrq : r < q)
    (hp : partner pos r q) (huv : P (n + r.val) = n + pos.length + r.val)
    (z : ℕ) (hz : z < n) (hzS : (⟨z, hz⟩ : Fin n) ∈ pos[r] ∩ pos[q]) :
    ∃ hw : P z < n, (⟨P z, hw⟩ : Fin n) ∈ (pos[r] ∪ pos[q]) \ (pos[r] ∩ pos[q]) := by
  have hzk : z < n + 2 * pos.length + t := by omega
  have hDl : Dlock pos ⟨z, hz⟩ := ⟨r, q, hrq, hp, hzS⟩
  have hzr : (⟨z, hz⟩ : Fin n) ∈ pos[r] := (Finset.mem_inter.mp hzS).1

  have nosel : ∀ (r' : Fin pos.length) (c : Bool), selAdj pos neg r' c ⟨z, hz⟩ →
      P z ≠ (if c then n + pos.length + r'.val else n + r'.val) := by
    intro r' c hs he
    obtain ⟨-, hzr', hs'⟩ := hs
    have hact : active pos r' := by
      rcases hs' with ⟨hsg, -⟩ | ⟨q'', -, hp'', -⟩
      · exact hsg.1
      · exact hp''.1
    rcases in_block_rows hd hp hzS hact hzr' with rfl | rfl
    ·
      have hvu : P (n + pos.length + r'.val) = n + r'.val := by
        have := hP.inv (n + r'.val) (by omega); rwa [huv] at this
      cases c
      · simp only [Bool.false_eq_true, if_false] at he
        have := hP.inv z hzk; rw [he, huv] at this; omega
      · simp only [if_true] at he
        have := hP.inv z hzk; rw [he, hvu] at this; omega
    ·
      rcases hs' with ⟨hsg, -⟩ | ⟨q'', hq'', hp'', -⟩
      · exact hsg.2.2 ⟨r, hrq, partner_symm hp⟩
      · have := partner_unique hd hp'' (partner_symm hp)
        rw [this] at hq''
        exact absurd (lt_trans hrq hq'') (lt_irrefl _)
  rcases name_cases hP z hz with ⟨hw, hn⟩ | ⟨hr, h1, _, hs⟩ | ⟨hr, h1, _, hs⟩ | ⟨_, hdm⟩
  · refine ⟨hw, ?_⟩

    have hbe : blockEdge pos ⟨z, hz⟩ ⟨P z, hw⟩ := by
      rcases le_total z (P z) with h | h
      · have e1 : (⟨min z (P z), by omega⟩ : Fin n) = ⟨z, hz⟩ := Fin.ext (min_eq_left h)
        have e2 : (⟨max z (P z), by omega⟩ : Fin n) = ⟨P z, hw⟩ := Fin.ext (max_eq_right h)
        rw [e1, e2] at hn
        exact hn.2.2.2.1 hDl
      · have e1 : (⟨min z (P z), by omega⟩ : Fin n) = ⟨P z, hw⟩ := Fin.ext (min_eq_right h)
        have e2 : (⟨max z (P z), by omega⟩ : Fin n) = ⟨z, hz⟩ := Fin.ext (max_eq_left h)
        rw [e1, e2] at hn
        exact blockEdge_symm (hn.2.2.2.2.1 hDl)
    obtain ⟨r', q', hrq', hp', hcase⟩ := hbe

    have hz' : (⟨z, hz⟩ : Fin n) ∈ pos[r'] ∨ (⟨z, hz⟩ : Fin n) ∈ pos[q'] := by
      rcases hcase with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl (Finset.mem_inter.mp h1).1
      · exact Finset.mem_union.mp (Finset.mem_sdiff.mp h2).1
    have er : r' = r ∧ q' = q := by
      rcases hz' with h | h
      · rcases in_block_rows hd hp hzS hp'.1 h with e | e
        · rw [e] at hp'
          exact ⟨e, partner_unique hd hp' hp⟩
        · rw [e] at hp' hrq'
          have e2 := partner_unique hd hp' (partner_symm hp)
          rw [e2] at hrq'
          exact absurd (lt_trans hrq hrq') (lt_irrefl _)
      · rcases in_block_rows hd hp hzS hp'.2.1 h with e | e
        · rw [e] at hp' hrq'
          have e2 := partner_unique hd hp (partner_symm hp')
          rw [← e2] at hrq'
          exact absurd (lt_trans hrq hrq') (lt_irrefl _)
        · rw [e] at hp'
          exact ⟨partner_unique hd (partner_symm hp') (partner_symm hp), e⟩
    obtain ⟨rfl, rfl⟩ := er
    rcases hcase with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h2
    · exact absurd hzS (Finset.mem_sdiff.mp h2).2
  · exact absurd (by simp; omega) (nosel ⟨P z - n, hr⟩ false hs)
  · exact absurd (by simp; omega) (nosel ⟨P z - n - pos.length, hr⟩ true hs)
  · exact absurd hDl hdm.2

def Hit (P : ℕ → ℕ) (R : Finset (Fin n)) : Prop :=
  ∃ z w : ℕ, ∃ hz : z < n, ∃ hw : w < n, (⟨z, hz⟩ : Fin n) ∈ R ∧ (⟨w, hw⟩ : Fin n) ∈ R ∧
    z ≠ w ∧ nameOf n pos.length P z = w

theorem hit_of_name (hP : PM pos neg t P) {R : Finset (Fin n)} (z : ℕ) (hz : z < n) (hw : P z < n)
    (h1 : (⟨z, hz⟩ : Fin n) ∈ R) (h2 : (⟨P z, hw⟩ : Fin n) ∈ R) : Hit (pos := pos) P R := by
  have hzk : z < n + 2 * pos.length + t := by omega
  refine ⟨z, P z, hz, hw, h1, h2, (hP.ne z hzk).symm, ?_⟩
  simp [nameOf, hw]

theorem block_hit (hd : Deg pos) (hP : PM pos neg t P) {r q : Fin pos.length} (hrq : r < q)
    (hp : partner pos r q) : Hit (pos := pos) P pos[r] ∧ Hit (pos := pos) P pos[q] := by
  have hS2 := hp.2.2.2
  have notsingle : ¬ single pos r := fun h => h.2.1 ⟨q, hrq, hp⟩
  rcases u_mate hP r.val r.isLt with ⟨hz0, hs0⟩ | ⟨huv, -⟩
  · rcases v_mate hP r.val r.isLt with ⟨hw0, hs1⟩ | ⟨he, -⟩
    ·
      have get : ∀ (c : Bool) (z : Fin n), selAdj pos neg r c z → z ∈ pos[r] ∩ pos[q] := by
        intro c z hs
        rcases hs.2.2 with ⟨hsg, -⟩ | ⟨q', -, hp', hzS, -⟩
        · exact absurd hsg notsingle
        · rwa [partner_unique hd hp' hp] at hzS
      have m0 := get false _ hs0
      have m1 := get true _ hs1
      have hzk : n + r.val < n + 2 * pos.length + t := by omega
      have hwk : n + pos.length + r.val < n + 2 * pos.length + t := by omega
      have iz := hP.inv (n + r.val) hzk
      have iw := hP.inv (n + pos.length + r.val) hwk
      have ne : P (n + r.val) ≠ P (n + pos.length + r.val) := by
        intro e; have := congrArg P e; rw [iz, iw] at this; omega
      have h1 : ¬ P (P (n + r.val)) < n := by rw [iz]; omega
      have h2 : P (P (n + r.val)) < n + pos.length := by rw [iz]; omega
      have e1 : nameOf n pos.length P (P (n + r.val)) = P (n + pos.length + r.val) := by
        simp only [nameOf, h1, h2, if_false, if_true]
        rw [iz, Nat.add_right_comm]
      simp only [Finset.mem_inter] at m0 m1
      exact ⟨⟨_, _, hz0, hw0, m0.1, m1.1, ne, e1⟩, ⟨_, _, hz0, hw0, m0.2, m1.2, ne, e1⟩⟩
    · exfalso
      have := hP.inv (n + pos.length + r.val) (by omega)
      rw [he] at this
      omega
  ·
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS2
    have ha : a ∈ pos[r] ∩ pos[q] := by rw [hSab]; simp
    have hb : b ∈ pos[r] ∩ pos[q] := by rw [hSab]; simp
    obtain ⟨hwa, ma⟩ := block_mate hd hP hrq hp huv a.val a.isLt ha
    obtain ⟨hwb, mb⟩ := block_mate hd hP hrq hp huv b.val b.isLt hb
    have hak : a.val < n + 2 * pos.length + t := by omega
    have hbk : b.val < n + 2 * pos.length + t := by omega
    have ne : P a.val ≠ P b.val := by
      intro e
      have := congrArg P e
      rw [hP.inv a.val hak, hP.inv b.val hbk] at this
      exact hab (Fin.ext this)
    have one : ∀ {A B : Finset (Fin n)}, A.card = 3 → (A ∩ B).card = 2 →
        ∀ x y, x ∈ A \ B → y ∈ A \ B → x = y := by
      intro A B hA hAB x y hx hy
      have hc : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
      exact Finset.card_le_one.mp (by omega) x hx y hy
    have side : ∀ {A B : Finset (Fin n)}, A.card = 3 → (A ∩ B).card = 2 → a ∈ B → b ∈ B →
        (⟨P a.val, hwa⟩ : Fin n) ∈ (B ∪ A) \ (B ∩ A) → (⟨P b.val, hwb⟩ : Fin n) ∈ (B ∪ A) \ (B ∩ A) →
        Hit (pos := pos) P B := by
      intro A B hA hAB haB hbB mA mB
      by_cases hra : (⟨P a.val, hwa⟩ : Fin n) ∈ B
      · exact hit_of_name hP a.val a.isLt hwa haB hra
      · by_cases hrb : (⟨P b.val, hwb⟩ : Fin n) ∈ B
        · exact hit_of_name hP b.val b.isLt hwb hbB hrb
        · exfalso
          have xa : (⟨P a.val, hwa⟩ : Fin n) ∈ A \ B := by
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at mA ⊢
            rcases mA.1 with h | h
            · exact absurd h hra
            · exact ⟨h, hra⟩
          have xb : (⟨P b.val, hwb⟩ : Fin n) ∈ A \ B := by
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at mB ⊢
            rcases mB.1 with h | h
            · exact absurd h hrb
            · exact ⟨h, hrb⟩
          exact ne (congrArg Fin.val (one hA hAB _ _ xa xb))
    have haS := Finset.mem_inter.mp ha
    have hbS := Finset.mem_inter.mp hb
    refine ⟨side hp.2.1.1 (by rw [Finset.inter_comm]; exact hS2) haS.1 hbS.1 ma mb, ?_⟩
    refine side hp.1.1 hS2 haS.2 hbS.2 ?_ ?_
    · rw [Finset.union_comm, Finset.inter_comm]; exact ma
    · rw [Finset.union_comm, Finset.inter_comm]; exact mb

theorem pos_hit (hd : Deg pos) (h3 : ∀ R ∈ pos, R.card ≤ 3) {s : ℕ} (hf : feasible pos neg s)
    (hP : PM pos neg t P) : ∀ r : Fin pos.length, Hit (pos := pos) P pos[r] := by
  have pair_hit : ∀ a b : Fin n, forcedWith pos a b → ∀ R : Finset (Fin n), a ∈ R → b ∈ R →
      Hit (pos := pos) P R := by
    intro a b hab R haR hbR
    obtain ⟨hw, hfw⟩ := forced_mate hP a.val a.isLt ⟨b, hab⟩
    have e : (⟨P a.val, hw⟩ : Fin n) = b := hf.2.2.2 a _ b hfw hab
    exact hit_of_name hP a.val a.isLt hw haR (by rw [e]; exact hbR)
  intro r
  obtain ⟨k, hk⟩ : ∃ k, r.val = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing r with
  | _ k ih =>
  have hmem : pos[r] ∈ pos := List.getElem_mem _
  have h2 := hf.1 _ hmem
  have h3' := h3 _ hmem
  by_cases hc2 : pos[r].card = 2
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc2
    exact pair_hit a b ⟨hab, he ▸ hmem⟩ pos[r] (by rw [he]; simp) (by rw [he]; simp)
  · have hc3 : pos[r].card = 3 := by omega
    by_cases hpp : hasPosPair pos pos[r]
    · obtain ⟨a, b, hab, ha, hb⟩ := hpp
      exact pair_hit a b hab _ ha hb
    · by_cases hfirst : ∀ q : Fin pos.length, q < r → pos[q] ≠ pos[r]
      · have hact : active pos r := ⟨hc3, hfirst, hpp⟩
        by_cases hh : holder pos r
        · obtain ⟨q, hrq, hp⟩ := hh
          exact (block_hit hd hP hrq hp).1
        · by_cases hs : second pos r
          · obtain ⟨q, hqr, hp⟩ := hs
            exact (block_hit hd hP hqr (partner_symm hp)).2
          · exact single_hit hP r ⟨hact, hh, hs⟩
      · push_neg at hfirst
        obtain ⟨q, hqr, he⟩ := hfirst
        rw [← he]
        exact ih q.val (by rw [← hk]; exact hqr) q rfl

def nameFun (hP : PM pos neg t P) (z : Fin n) : Fin n := ⟨nameOf n pos.length P z.val, nameOf_lt hP z.val z.isLt⟩

theorem nameFun_inv (hP : PM pos neg t P) : Function.Involutive (nameFun hP) := by
  intro z; apply Fin.ext; simp only [nameFun]; exact nameOf_inv hP z.val z.isLt

def nameInv (hP : PM pos neg t P) : Equiv.Perm (Fin n) := (nameFun_inv hP).toPerm _

theorem nameInv_apply (hP : PM pos neg t P) (z : Fin n) :
    (nameInv hP z).val = nameOf n pos.length P z.val := rfl

theorem nameInv_valid (hd : Deg pos) (h3 : ∀ R ∈ pos, R.card ≤ 3) {s : ℕ} (hf : feasible pos neg s)
    (ht : t = n - 2 * s) (hP : PM pos neg t P) :
    Function.Involutive (nameInv hP) ∧
    (∀ R ∈ pos, ∃ e ∈ Core.edgesOf (nameInv hP), Core.pairEnds e ⊆ R) ∧
    ((∀ z ∈ neg, Disjoint z.1 z.2) ∧ Core.edgesOf (nameInv hP) ⊆
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧
        ∀ z ∈ neg, ¬ Core.pairEnds e ⊆ z.1 ∧ ¬ Core.pairEnds e ⊆ z.2)) ∧
    (Core.edgesOf (nameInv hP)).card = s := by
  have hinv : Function.Involutive (nameInv hP) := Function.Involutive.toPerm_involutive _
  refine ⟨hinv, ?_, ⟨hf.2.1, ?_⟩, ?_⟩
  · intro R hR
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hR
    obtain ⟨z, w, hz, hw, hzR, hwR, hzw, he⟩ := pos_hit hd h3 hf hP ⟨r, hr⟩
    have hpz : nameInv hP ⟨z, hz⟩ = ⟨w, hw⟩ := Fin.ext (by rw [nameInv_apply]; exact he)
    rcases lt_or_gt_of_ne hzw with h | h
    · refine ⟨(⟨z, hz⟩, ⟨w, hw⟩), ?_, ?_⟩
      · simp only [Core.edgesOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h, hpz⟩
      · intro a ha
        simp only [Core.pairEnds, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
    · refine ⟨(⟨w, hw⟩, ⟨z, hz⟩), ?_, ?_⟩
      · simp only [Core.edgesOf, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨h, ?_⟩
        rw [← hpz]; exact hinv _
      · intro a ha
        simp only [Core.pairEnds, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
  · intro e he
    simp only [Core.edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨he.1, ?_⟩
    have hne : nameOf n pos.length P e.1.val ≠ e.1.val := by
      intro h'
      apply he.1.ne
      apply Fin.ext
      have := nameInv_apply hP e.1
      rw [he.2, h'] at this
      exact this.symm
    have hal := nameOf_allowed hd hP e.1.val e.1.isLt hne
    have e2 : (⟨nameOf n pos.length P e.1.val, nameOf_lt hP e.1.val e.1.isLt⟩ : Fin n) = e.2 :=
      Fin.ext (by have := nameInv_apply hP e.1; rw [he.2] at this; exact this.symm)
    rw [e2] at hal
    intro z hz
    have := hal.2 z hz
    simp only [Core.pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact this
  · have two := Comb.two_cycles (nameInv hP) hinv
    have fix : (Finset.univ.filter (fun i => nameInv hP i = i)).card = t := by
      refine Eq.trans ?_ (dummy_count hP)
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨i.isLt, (nameOf_fix hP i.val i.isLt).mp ?_⟩
        have := congrArg Fin.val hi
        rwa [nameInv_apply] at this
      · intro a _ b _ h; exact Fin.ext h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_range] at hz
        refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Fin.ext
        rw [nameInv_apply]
        exact (nameOf_fix hP z hz.1).mpr hz.2
    have hs := hf.2.2.1
    simp only [Core.edgesOf]
    omega

end valid

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section uniq

variable {n : ℕ} {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))}

theorem selAdj_active {r : Fin pos.length} {c : Bool} {z : Fin n} (h : selAdj pos neg r c z) :
    active pos r := by
  rcases h.2.2 with ⟨hs, -⟩ | ⟨q, -, hp, -⟩
  · exact hs.1
  · exact hp.1

theorem selAdj_block (hd : Deg pos) {r q r' : Fin pos.length} (hrq : r < q) (hp : partner pos r q)
    {c : Bool} {z : Fin n} (hz : z ∈ pos[r] ∩ pos[q]) (h : selAdj pos neg r' c z) :
    r' = r ∧ ∃ q', r < q' ∧ partner pos r q' ∧ z ∈ pos[r] ∩ pos[q'] ∧
      rank (pos[r] ∩ pos[q']) z = (if c then 1 else 0) := by
  have hact := selAdj_active h
  rcases in_block_rows hd hp hz hact h.2.1 with e | e
  · subst e
    rcases h.2.2 with ⟨hs, -⟩ | ⟨q', hq', hp', hzS, hrk, -⟩
    · exact absurd ⟨q, hrq, hp⟩ hs.2.1
    · exact ⟨rfl, q', hq', hp', hzS, hrk⟩
  · subst e
    exfalso
    rcases h.2.2 with ⟨hs, -⟩ | ⟨q', hq', hp', -⟩
    · exact hs.2.2 ⟨r, hrq, partner_symm hp⟩
    · have := partner_unique hd hp' (partner_symm hp)
      subst this
      exact absurd (lt_trans hrq hq') (lt_irrefl _)

theorem sel_pair_shared (hd : Deg pos) {r : Fin pos.length} {c c' : Bool} {z w : Fin n}
    (hz : selAdj pos neg r c z) (hw : selAdj pos neg r c' w) (q : Fin pos.length) (hrq : r < q)
    (hp : partner pos r q) : z ∈ pos[r] ∩ pos[q] ∧ w ∈ pos[r] ∩ pos[q] := by
  have get : ∀ (c : Bool) (x : Fin n), selAdj pos neg r c x → x ∈ pos[r] ∩ pos[q] := by
    intro c x h
    rcases h.2.2 with ⟨hs, -⟩ | ⟨q', -, hp', hx, -⟩
    · exact absurd ⟨q, hrq, hp⟩ hs.2.1
    · rwa [partner_unique hd hp' hp] at hx
  exact ⟨get c z hz, get c' w hw⟩

theorem direct_not_sel (hd : Deg pos) {r : Fin pos.length} {c c' : Bool} {z w : Fin n}
    (hz : selAdj pos neg r c z) (hw : selAdj pos neg r c' w) (hne : nameEdge pos neg z w) : False := by
  have hin : insideActive pos z w := ⟨r, selAdj_active hz, hz.2.1, hw.2.1⟩
  obtain ⟨r', q', hrq', hp', hc⟩ := hne.2.2.2.2.2 hin
  rcases hc with ⟨hzS, hwX⟩ | ⟨hwS, hzX⟩
  · obtain ⟨e, -⟩ := selAdj_block hd hrq' hp' hzS hz
    subst e
    have := (sel_pair_shared hd hz hw q' hrq' hp').2
    exact (Finset.mem_sdiff.mp hwX).2 this
  · obtain ⟨e, -⟩ := selAdj_block hd hrq' hp' hwS hw
    subst e
    have := (sel_pair_shared hd hz hw q' hrq' hp').1
    exact (Finset.mem_sdiff.mp hzX).2 this

open Classical in

theorem single_tab {r : Fin pos.length} {c : Bool} {z : Fin n} (hs : single pos r) (h : selAdj pos neg r c z) :
    tab c (decide (bit pos neg r 0 1)) (decide (bit pos neg r 0 2)) (decide (bit pos neg r 1 2))
      (rank pos[r] z) = true := by
  rcases h.2.2 with ⟨-, b01, b02, b12, e01, e02, e12, ht⟩ | ⟨q, hrq, hp, -⟩
  · have g01 : decide (bit pos neg r 0 1) = b01 := Bool.eq_iff_iff.mpr (by simp [e01])
    have g02 : decide (bit pos neg r 0 2) = b02 := Bool.eq_iff_iff.mpr (by simp [e02])
    have g12 : decide (bit pos neg r 1 2) = b12 := Bool.eq_iff_iff.mpr (by simp [e12])
    rw [g01, g02, g12]; exact ht
  · exact absurd ⟨q, hrq, hp⟩ hs.2.1

theorem selAdj_kind {r : Fin pos.length} {c : Bool} {z : Fin n} (h : selAdj pos neg r c z) :
    single pos r ∨ holder pos r := by
  rcases h.2.2 with ⟨hs, -⟩ | ⟨q, hrq, hp, -⟩
  · exact Or.inl hs
  · exact Or.inr ⟨q, hrq, hp⟩

open Classical in

theorem sel_unique (hd : Deg pos) {r r' : Fin pos.length} {c c' : Bool} {z w : Fin n} (hzw : z ≠ w)
    (h1 : selAdj pos neg r c z) (h2 : selAdj pos neg r (!c) w)
    (h3 : selAdj pos neg r' c' z) (h4 : selAdj pos neg r' (!c') w) : r = r' ∧ c = c' := by
  have er : r = r' := by
    by_contra hne
    have a1 := selAdj_active h1
    have a2 := selAdj_active h3
    have d := active_distinct a1 a2 hne
    have sub : ({z, w} : Finset (Fin n)) ⊆ pos[r] ∩ pos[r'] := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.2.1, h3.2.1⟩
      · exact Finset.mem_inter.mpr ⟨h2.2.1, h4.2.1⟩
    have c2 : 2 ≤ (pos[r] ∩ pos[r']).card := by
      have := Finset.card_le_card sub; rwa [Finset.card_pair hzw] at this
    have c3 : (pos[r] ∩ pos[r']).card ≤ 2 := by
      by_contra hc
      have h3' : (pos[r] ∩ pos[r']).card = 3 := by
        have := Finset.card_le_card (Finset.inter_subset_left : pos[r] ∩ pos[r'] ⊆ pos[r])
        rw [a1.1] at this; omega
      have e1 : pos[r] ∩ pos[r'] = pos[r] :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3', a1.1])
      have e2 : pos[r] ∩ pos[r'] = pos[r'] :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3', a2.1])
      exact d (e1.symm.trans e2)
    have hp : partner pos r r' := ⟨a1, a2, hne, by omega⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    ·
      rcases selAdj_kind h3 with hs | ⟨q, hq, hp'⟩
      · exact hs.2.2 ⟨r, hlt, partner_symm hp⟩
      · have := partner_unique hd hp' (partner_symm hp)
        subst this; exact absurd (lt_trans hlt hq) (lt_irrefl _)
    · rcases selAdj_kind h1 with hs | ⟨q, hq, hp'⟩
      · exact hs.2.2 ⟨r', hlt, hp⟩
      · have := partner_unique hd hp' hp
        subst this; exact absurd (lt_trans hlt hq) (lt_irrefl _)
  subst er
  refine ⟨rfl, ?_⟩
  rcases selAdj_kind h1 with hs | ⟨q, hrq, hp⟩
  · have t1 := single_tab hs h1
    have t2 := single_tab hs h2
    have t3 := single_tab hs h3
    have t4 := single_tab hs h4
    have hi := tab_lt3 _ _ _ _ _ t1
    have hj := tab_lt3 _ _ _ _ _ t2
    have hij : rank pos[r] z ≠ rank pos[r] w := fun e => hzw (rank_inj h1.2.1 h2.2.1 e)
    by_contra hcc
    have hc' : c' = !c := by cases c <;> cases c' <;> simp_all
    subst hc'
    have hne : (⟨_, hi⟩ : Fin 3) ≠ ⟨_, hj⟩ := fun e => hij (congrArg Fin.val e)
    have hne' : (⟨_, hj⟩ : Fin 3) ≠ ⟨_, hi⟩ := fun e => hij (congrArg Fin.val e).symm
    cases c
    · simp only [Bool.not_false, Bool.not_true] at t1 t2 t3 t4
      have pb := tab_sound _ _ _ (⟨_, hi⟩ : Fin 3) (⟨_, hj⟩ : Fin 3) t1 t2 hne
      have ex := (tab_exact _ _ _ (⟨_, hi⟩ : Fin 3) (⟨_, hj⟩ : Fin 3) hne pb).2
      rw [t1, t2, t3, t4] at ex
      exact absurd ex (by decide)
    · simp only [Bool.not_false, Bool.not_true] at t1 t2 t3 t4
      have pb := tab_sound _ _ _ (⟨_, hj⟩ : Fin 3) (⟨_, hi⟩ : Fin 3) t2 t1 hne'
      have ex := (tab_exact _ _ _ (⟨_, hj⟩ : Fin 3) (⟨_, hi⟩ : Fin 3) hne' pb).2
      rw [t1, t2, t3, t4] at ex
      exact absurd ex (by decide)
  · have getr : ∀ (c : Bool), selAdj pos neg r c z → rank (pos[r] ∩ pos[q]) z = (if c then 1 else 0) := by
      intro c h
      rcases h.2.2 with ⟨hs, -⟩ | ⟨q', -, hp', -, hrk, -⟩
      · exact absurd ⟨q, hrq, hp⟩ hs.2.1
      · rwa [partner_unique hd hp' hp] at hrk
    have e1 := getr c h1
    have e2 := getr c' h3
    rw [e1] at e2
    cases c <;> cases c' <;> simp_all

variable {t : ℕ}

theorem name_shape {P : ℕ → ℕ} (hP : PM pos neg t P) (z : ℕ) (hz : z < n)
    (hne : nameOf n pos.length P z ≠ z) :
    (P z < n ∧ P z = nameOf n pos.length P z) ∨
    (∃ (r : Fin pos.length) (c : Bool), P z = (if c then n + pos.length + r.val else n + r.val) ∧
      selAdj pos neg r c ⟨z, hz⟩ ∧
      selAdj pos neg r (!c) ⟨nameOf n pos.length P z, nameOf_lt hP z hz⟩) := by
  have hzk : z < n + 2 * pos.length + t := by omega
  by_cases h1 : P z < n
  · left; exact ⟨h1, by simp [nameOf, h1]⟩
  · right
    by_cases h2 : P z < n + pos.length
    · have hr : P z - n < pos.length := by omega
      refine ⟨⟨P z - n, hr⟩, false, by simp; omega, ?_, ?_⟩
      · rcases u_mate hP (P z - n) hr with ⟨_, hs⟩ | ⟨he, -⟩
        · have e : P (n + (P z - n)) = z := by rw [show n + (P z - n) = P z by omega]; exact hP.inv z hzk
          simp only [e] at hs; exact hs
        · rw [show n + (P z - n) = P z by omega, hP.inv z hzk] at he; omega
      · have en : nameOf n pos.length P z = P (n + pos.length + (P z - n)) := by
          simp only [nameOf, h1, h2, if_false, if_true]; congr 1; omega
        rcases v_mate hP (P z - n) hr with ⟨_, hs⟩ | ⟨he, -⟩
        · simp only [Bool.not_false]
          have e2 : (⟨nameOf n pos.length P z, nameOf_lt hP z hz⟩ : Fin n) =
              ⟨P (n + pos.length + (P z - n)), by rw [← en]; exact nameOf_lt hP z hz⟩ := Fin.ext en
          rw [e2]; exact hs
        · exfalso
          have := hP.inv (n + pos.length + (P z - n)) (by omega)
          rw [he, show n + (P z - n) = P z by omega, hP.inv z hzk] at this; omega
    · have h3 : P z < n + 2 * pos.length := by
        by_contra h3
        exact hne (by simp [nameOf, h1, h2, h3])
      have hr : P z - n - pos.length < pos.length := by omega
      refine ⟨⟨P z - n - pos.length, hr⟩, true, by simp; omega, ?_, ?_⟩
      · rcases v_mate hP (P z - n - pos.length) hr with ⟨_, hs⟩ | ⟨he, -⟩
        · have e : P (n + pos.length + (P z - n - pos.length)) = z := by
            rw [show n + pos.length + (P z - n - pos.length) = P z by omega]; exact hP.inv z hzk
          simp only [e] at hs; exact hs
        · rw [show n + pos.length + (P z - n - pos.length) = P z by omega, hP.inv z hzk] at he; omega
      · have en : nameOf n pos.length P z = P (n + (P z - n - pos.length)) := by
          simp only [nameOf, h1, h2, h3, if_false, if_true]; congr 1; omega
        rcases u_mate hP (P z - n - pos.length) hr with ⟨_, hs⟩ | ⟨he, -⟩
        · simp only [Bool.not_true]
          have e2 : (⟨nameOf n pos.length P z, nameOf_lt hP z hz⟩ : Fin n) =
              ⟨P (n + (P z - n - pos.length)), by rw [← en]; exact nameOf_lt hP z hz⟩ := Fin.ext en
          rw [e2]; exact hs
        · exfalso
          have := hP.inv (n + (P z - n - pos.length)) (by omega)
          rw [he, show n + pos.length + (P z - n - pos.length) = P z by omega, hP.inv z hzk] at this; omega

theorem direct_edge {P : ℕ → ℕ} (hP : PM pos neg t P) (z : ℕ) (hz : z < n) (hw : P z < n) :
    (z < P z ∧ nameEdge pos neg ⟨z, hz⟩ ⟨P z, hw⟩) ∨ (P z < z ∧ nameEdge pos neg ⟨P z, hw⟩ ⟨z, hz⟩) := by
  have hzk : z < n + 2 * pos.length + t := by omega
  rcases name_cases hP z hz with ⟨_, hn⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨h1, _⟩
  · rcases lt_or_gt_of_ne (hP.ne z hzk).symm with h | h
    · left
      have e1 : (⟨min z (P z), by omega⟩ : Fin n) = ⟨z, hz⟩ := Fin.ext (min_eq_left h.le)
      have e2 : (⟨max z (P z), by omega⟩ : Fin n) = ⟨P z, hw⟩ := Fin.ext (max_eq_right h.le)
      rw [e1, e2] at hn; exact ⟨h, hn⟩
    · right
      have e1 : (⟨min z (P z), by omega⟩ : Fin n) = ⟨P z, hw⟩ := Fin.ext (min_eq_right h.le)
      have e2 : (⟨max z (P z), by omega⟩ : Fin n) = ⟨z, hz⟩ := Fin.ext (max_eq_left h.le)
      rw [e1, e2] at hn; exact ⟨h, hn⟩
  · omega
  · omega
  · omega

theorem pm_unique (hd : Deg pos) {P Q : ℕ → ℕ} (hP : PM pos neg t P) (hQ : PM pos neg t Q)
    (hname : ∀ z, z < n → nameOf n pos.length P z = nameOf n pos.length Q z)
    (hdum : ∀ d, n + 2 * pos.length ≤ d → d < n + 2 * pos.length + t → P d = Q d) :
    ∀ a, a < n + 2 * pos.length + t → P a = Q a := by
  have names : ∀ z, z < n → P z = Q z := by
    intro z hz
    have hzk : z < n + 2 * pos.length + t := by omega
    by_cases hfix : nameOf n pos.length P z = z
    · have hPd := (nameOf_fix hP z hz).mp hfix
      have hlt := hP.lt z hzk
      have e1 : P (P z) = z := hP.inv z hzk
      have e2 : Q (P z) = z := by rw [← hdum (P z) hPd hlt]; exact e1
      have := hQ.inv (P z) hlt
      rw [e2] at this
      exact this.symm
    · have hQne : nameOf n pos.length Q z ≠ z := by rw [← hname z hz]; exact hfix
      have key : ∀ (w : Fin n), w.val = nameOf n pos.length P z → (⟨z, hz⟩ : Fin n) ≠ w := by
        intro w hw e; apply hfix; rw [← hw, ← e]
      rcases name_shape hP z hz hfix with ⟨hp1, hp2⟩ | ⟨r, c, hpz, hs1, hs2⟩
      · rcases name_shape hQ z hz hQne with ⟨hq1, hq2⟩ | ⟨r', c', hqz, hs3, hs4⟩
        · rw [hp2, hq2, hname z hz]
        · exfalso
          have hs4' : selAdj pos neg r' (!c') ⟨P z, hp1⟩ := by
            have e : (⟨P z, hp1⟩ : Fin n) = ⟨nameOf n pos.length Q z, nameOf_lt hQ z hz⟩ :=
              Fin.ext (show P z = nameOf n pos.length Q z from hp2.trans (hname z hz))
            rw [e]; exact hs4
          rcases direct_edge hP z hz hp1 with ⟨_, hn⟩ | ⟨_, hn⟩
          · exact direct_not_sel hd hs3 hs4' hn
          · exact direct_not_sel hd hs4' hs3 hn
      · rcases name_shape hQ z hz hQne with ⟨hq1, hq2⟩ | ⟨r', c', hqz, hs3, hs4⟩
        · exfalso
          have hs2' : selAdj pos neg r (!c) ⟨Q z, hq1⟩ := by
            have e : (⟨Q z, hq1⟩ : Fin n) = ⟨nameOf n pos.length P z, nameOf_lt hP z hz⟩ :=
              Fin.ext (show Q z = nameOf n pos.length P z from hq2.trans (hname z hz).symm)
            rw [e]; exact hs2
          rcases direct_edge hQ z hz hq1 with ⟨_, hn⟩ | ⟨_, hn⟩
          · exact direct_not_sel hd hs1 hs2' hn
          · exact direct_not_sel hd hs2' hs1 hn
        · have hs4' : selAdj pos neg r' (!c') ⟨nameOf n pos.length P z, nameOf_lt hP z hz⟩ := by
            have e : (⟨nameOf n pos.length P z, nameOf_lt hP z hz⟩ : Fin n) =
                ⟨nameOf n pos.length Q z, nameOf_lt hQ z hz⟩ := Fin.ext (hname z hz)
            rw [e]; exact hs4
          obtain ⟨rfl, rfl⟩ := sel_unique hd (key _ rfl) hs1 hs2 hs3 hs4'
          rw [hpz, hqz]
  have usel : ∀ r, r < pos.length → P (n + r) = Q (n + r) := by
    intro r hr
    have hk : n + r < n + 2 * pos.length + t := by omega
    rcases u_mate hP r hr with ⟨hz, -⟩ | ⟨he, -⟩
    · have e := names (P (n + r)) hz
      rw [hP.inv (n + r) hk] at e
      have := hQ.inv (P (n + r)) (by omega)
      rw [← e] at this
      exact this.symm
    · rcases u_mate hQ r hr with ⟨hz', -⟩ | ⟨he', -⟩
      · exfalso
        have e := names (Q (n + r)) hz'
        rw [hQ.inv (n + r) hk] at e
        have := hP.inv (Q (n + r)) (by omega)
        rw [e, he] at this
        omega
      · rw [he, he']
  have vsel : ∀ r, r < pos.length → P (n + pos.length + r) = Q (n + pos.length + r) := by
    intro r hr
    have hk : n + pos.length + r < n + 2 * pos.length + t := by omega
    rcases v_mate hP r hr with ⟨hz, -⟩ | ⟨he, -⟩
    · have e := names (P (n + pos.length + r)) hz
      rw [hP.inv _ hk] at e
      have := hQ.inv (P (n + pos.length + r)) (by omega)
      rw [← e] at this
      exact this.symm
    · rcases v_mate hQ r hr with ⟨hz', -⟩ | ⟨he', -⟩
      · exfalso
        have e := names (Q (n + pos.length + r)) hz'
        rw [hQ.inv _ hk] at e
        have := hP.inv (Q (n + pos.length + r)) (by omega)
        rw [e, he] at this
        omega
      · rw [he, he']
  intro a ha
  by_cases h1 : a < n
  · exact names a h1
  · by_cases h2 : a < n + pos.length
    · have := usel (a - n) (by omega)
      rwa [show n + (a - n) = a by omega] at this
    · by_cases h3 : a < n + 2 * pos.length
      · have := vsel (a - n - pos.length) (by omega)
        rwa [show n + pos.length + (a - n - pos.length) = a by omega] at this
      · exact hdum a (by omega) ha

end uniq

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section lift

variable {n : ℕ} {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))}

structure VP (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
    (p : Equiv.Perm (Fin n)) : Prop where
  inv : Function.Involutive p
  hit : ∀ R ∈ pos, ∃ i ∈ R, p i ≠ i ∧ p i ∈ R
  alw : ∀ i, p i ≠ i → allowed neg i (p i)

variable {p : Equiv.Perm (Fin n)}

theorem VP.forced_eq (hv : VP pos neg p) {a f : Fin n} (h : forcedWith pos a f) : p a = f := by
  obtain ⟨i, hi, hne, hpi⟩ := hv.hit _ h.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hpi
  rcases hi with rfl | rfl
  · rcases hpi with h' | h'
    · exact absurd h' hne
    · exact h'
  · rcases hpi with h' | h'
    · rw [← h', hv.inv]
    · exact absurd h' hne

theorem VP.not_forced (hv : VP pos neg p) {r : Fin pos.length} (hr : active pos r) {z : Fin n}
    (hz : z ∈ pos[r]) (hpz : p z ∈ pos[r]) : ¬ forced pos z := by
  rintro ⟨f, hf⟩
  have e := hv.forced_eq hf
  apply hr.2.2
  exact ⟨z, f, hf, hz, e ▸ hpz⟩

def Realized (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
    (p : Equiv.Perm (Fin n)) (r : Fin pos.length) (c : Bool) (z w : Fin n) : Prop :=
  selAdj pos neg r c z ∧ selAdj pos neg r (!c) w ∧ p z = w ∧ z ≠ w

theorem Realized.symm (hv : VP pos neg p) {r : Fin pos.length} {c : Bool} {z w : Fin n}
    (h : Realized pos neg p r c z w) : Realized pos neg p r (!c) w z :=
  ⟨h.2.1, by rw [Bool.not_not]; exact h.1, by rw [← h.2.2.1, hv.inv], h.2.2.2.symm⟩

theorem same_pair (hv : VP pos neg p) {R : Finset (Fin n)} (hR : R.card ≤ 3) {z w z' w' : Fin n}
    (hz : z ∈ R) (hw : w ∈ R) (hz' : z' ∈ R) (hw' : w' ∈ R) (e : p z = w) (e' : p z' = w')
    (ne : z ≠ w) (ne' : z' ≠ w') : (z = z' ∧ w = w') ∨ (z = w' ∧ w = z') := by
  by_contra hno
  push_neg at hno

  have hzz' : z ≠ z' := fun h => hno.1 h (by rw [← e, ← e', h])
  have hzw' : z ≠ w' := fun h => hno.2 h (by rw [← e, h, ← e', hv.inv])
  have hwz' : w ≠ z' := fun h => hzw' (by rw [← hv.inv z, e, h, e'])
  have hww' : w ≠ w' := fun h => hzz' (by rw [← hv.inv z, ← hv.inv z', e, e', h])
  have sub : ({z, w, z', w'} : Finset (Fin n)) ⊆ R := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have c4 : ({z, w, z', w'} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair ne']
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hwz', hww'⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne, hzz', hzw'⟩
  have := Finset.card_le_card sub
  omega

theorem realized_unique (hd : Deg pos) (hv : VP pos neg p) {r : Fin pos.length} {c : Bool}
    {z w z' w' : Fin n} (h : Realized pos neg p r c z w) (h' : Realized pos neg p r c z' w') :
    z = z' ∧ w = w' := by
  have hR : pos[r].card ≤ 3 := (selAdj_active h.1).1.le
  rcases same_pair hv hR h.1.2.1 h.2.1.2.1 h'.1.2.1 h'.2.1.2.1 h.2.2.1 h'.2.2.1 h.2.2.2 h'.2.2.2
    with e | ⟨e1, e2⟩
  · exact e
  · exfalso
    subst e1; subst e2
    obtain ⟨-, hc⟩ := sel_unique hd h.2.2.2 h.1 h.2.1 h'.2.1 (by rw [Bool.not_not]; exact h'.1)
    cases c <;> simp at hc

open Classical in

theorem pairBit_of_allowed {r : Fin pos.length} (hc : pos[r].card = 3) {x y : Fin n}
    (hx : x ∈ pos[r]) (hy : y ∈ pos[r]) (hal : allowed neg x y) :
    pairBit (decide (bit pos neg r 0 1)) (decide (bit pos neg r 0 2)) (decide (bit pos neg r 1 2))
      (rank pos[r] x) (rank pos[r] y) = true := by
  have hxy : x ≠ y := hal.1
  have hi := rank_lt_card hx
  have hj := rank_lt_card hy
  rw [hc] at hi hj
  have hij : rank pos[r] x ≠ rank pos[r] y := fun e => hxy (rank_inj hx hy e)
  have b1 : ∀ a b, rank pos[r] x = a → rank pos[r] y = b → bit pos neg r a b :=
    fun a b ha hb => ⟨x, hx, y, hy, ha, hb, hal⟩
  have b2 : ∀ a b, rank pos[r] y = a → rank pos[r] x = b → bit pos neg r a b :=
    fun a b ha hb => ⟨y, hy, x, hx, ha, hb, allowed_symm hal⟩
  unfold pairBit
  interval_cases hi' : rank pos[r] x <;> interval_cases hj' : rank pos[r] y <;>
    simp_all [b1, b2]

open Classical in

theorem single_realized (hv : VP pos neg p) {r : Fin pos.length} (hs : single pos r) :
    ∃ z w, Realized pos neg p r false z w := by
  obtain ⟨x, hx, hne, hpx⟩ := hv.hit _ (List.getElem_mem r.isLt)
  replace hx : x ∈ pos[r] := hx
  replace hpx : p x ∈ pos[r] := hpx
  have hfx := hv.not_forced hs.1 hx hpx
  have hfy := hv.not_forced hs.1 hpx (by rw [hv.inv]; exact hx)
  have hal := hv.alw x hne
  have pb := pairBit_of_allowed hs.1.1 hx hpx hal
  have hi := rank_lt_card hx
  have hj := rank_lt_card hpx
  rw [hs.1.1] at hi hj
  have hij : (⟨_, hi⟩ : Fin 3) ≠ ⟨_, hj⟩ := fun e => hne (rank_inj hpx hx (congrArg Fin.val e).symm)
  have ex := (tab_exact _ _ _ (⟨_, hi⟩ : Fin 3) (⟨_, hj⟩ : Fin 3) hij pb).1
  have mk : ∀ (c : Bool) (z : Fin n), z ∈ pos[r] → ¬ forced pos z →
      tab c (decide (bit pos neg r 0 1)) (decide (bit pos neg r 0 2)) (decide (bit pos neg r 1 2))
        (rank pos[r] z) = true → selAdj pos neg r c z := by
    intro c z hz hf ht
    exact ⟨hf, hz, Or.inl ⟨hs, _, _, _, by simp, by simp, by simp, ht⟩⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at ex
  rcases ex with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨x, p x, mk false x hx hfx h1, mk true _ hpx hfy h2, rfl, fun e => hne e.symm⟩
  · refine ⟨p x, x, mk false _ hpx hfy h1, mk true x hx hfx h2, hv.inv x, hne⟩

theorem rank_pair {S : Finset (Fin n)} {a b : Fin n} (hab : a < b) (hS : S = {a, b}) :
    rank S a = 0 ∧ rank S b = 1 := by
  subst hS
  constructor
  · unfold rank
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact lt_irrefl _
    · exact not_lt.mpr hab.le
  · unfold rank
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd h (lt_irrefl _)
    · rintro rfl; exact ⟨Or.inl rfl, hab⟩

theorem holder_realized (hv : VP pos neg p) {r q : Fin pos.length} (hrq : r < q) (hp : partner pos r q)
    {a b : Fin n} (hab : a < b) (hS : pos[r] ∩ pos[q] = {a, b}) (hpab : p a = b) :
    Realized pos neg p r false a b := by
  have ha : a ∈ pos[r] ∩ pos[q] := by rw [hS]; simp
  have hb : b ∈ pos[r] ∩ pos[q] := by rw [hS]; simp
  have haR := (Finset.mem_inter.mp ha).1
  have hbR := (Finset.mem_inter.mp hb).1
  have hne : a ≠ b := hab.ne
  have hal := hv.alw a (by rw [hpab]; exact hne.symm)
  rw [hpab] at hal
  obtain ⟨r0, r1⟩ := rank_pair hab hS
  refine ⟨⟨hv.not_forced hp.1 haR (by rw [hpab]; exact hbR), haR, Or.inr ⟨q, hrq, hp, ha, by simpa using r0,
      a, ha, b, hb, hal⟩⟩,
    ⟨hv.not_forced hp.1 hbR (by rw [← hpab, hv.inv]; exact haR), hbR, Or.inr ⟨q, hrq, hp, hb, by simpa using r1,
      a, ha, b, hb, hal⟩⟩, hpab, hne⟩

end lift

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section lift2

variable {n : ℕ} {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))}
variable {p : Equiv.Perm (Fin n)} {t : ℕ}

open Classical

noncomputable def lift (p : Equiv.Perm (Fin n)) (β : Fin t ≃ {z : Fin n // p z = z}) (a : ℕ) : ℕ :=
  if ha : a < n then
    if hz : p ⟨a, ha⟩ = ⟨a, ha⟩ then n + 2 * pos.length + (β.symm ⟨⟨a, ha⟩, hz⟩).val
    else if h : ∃ rc : Fin pos.length × Bool, Realized pos neg p rc.1 rc.2 ⟨a, ha⟩ (p ⟨a, ha⟩) then
      (if (Classical.choose h).2 then n + pos.length + (Classical.choose h).1.val
        else n + (Classical.choose h).1.val)
    else (p ⟨a, ha⟩).val
  else if hu : a < n + pos.length then
    if h : ∃ zw : Fin n × Fin n, Realized pos neg p ⟨a - n, by omega⟩ false zw.1 zw.2 then
      (Classical.choose h).1.val else a + pos.length
  else if hv : a < n + 2 * pos.length then
    if h : ∃ zw : Fin n × Fin n, Realized pos neg p ⟨a - n - pos.length, by omega⟩ true zw.1 zw.2 then
      (Classical.choose h).1.val else a - pos.length
  else if hd : a < n + 2 * pos.length + t then
    ((β ⟨a - n - 2 * pos.length, by omega⟩).val).val
  else a

variable (hd : Deg pos) (hv : VP pos neg p) (β : Fin t ≃ {z : Fin n // p z = z})
include hd hv

theorem lift_fix (z : Fin n) (hz : p z = z) :
    lift (pos := pos) (neg := neg) p β z.val = n + 2 * pos.length + (β.symm ⟨z, hz⟩).val := by
  unfold lift
  rw [dif_pos z.isLt, dif_pos (by simpa using hz)]

theorem lift_sel (z : Fin n) (r : Fin pos.length) (c : Bool) (h : Realized pos neg p r c z (p z)) :
    lift (pos := pos) (neg := neg) p β z.val = (if c then n + pos.length + r.val else n + r.val) := by
  have hne : p z ≠ z := fun e => h.2.2.2 e.symm
  have ex : ∃ rc : Fin pos.length × Bool, Realized pos neg p rc.1 rc.2 ⟨z.val, z.isLt⟩ (p ⟨z.val, z.isLt⟩) :=
    ⟨(r, c), h⟩
  unfold lift
  rw [dif_pos z.isLt, dif_neg (by simpa using hne), dif_pos ex]
  have spec := Classical.choose_spec ex
  obtain ⟨e1, e2⟩ := sel_unique hd h.2.2.2 spec.1 spec.2.1 h.1 h.2.1
  rw [e1, e2]

theorem lift_direct (z : Fin n) (hne : p z ≠ z)
    (h : ∀ (r : Fin pos.length) (c : Bool), ¬ Realized pos neg p r c z (p z)) :
    lift (pos := pos) (neg := neg) p β z.val = (p z).val := by
  have nex : ¬ ∃ rc : Fin pos.length × Bool, Realized pos neg p rc.1 rc.2 ⟨z.val, z.isLt⟩ (p ⟨z.val, z.isLt⟩) :=
    fun ⟨rc, hrc⟩ => h rc.1 rc.2 hrc
  unfold lift
  rw [dif_pos z.isLt, dif_neg (by simpa using hne), dif_neg nex]

theorem lift_u (r : Fin pos.length) :
    lift (pos := pos) (neg := neg) p β (n + r.val) =
      if h : ∃ zw : Fin n × Fin n, Realized pos neg p r false zw.1 zw.2 then (Classical.choose h).1.val
      else n + pos.length + r.val := by
  unfold lift
  rw [dif_neg (by omega), dif_pos (by omega)]
  have e : (⟨n + r.val - n, by omega⟩ : Fin pos.length) = r := Fin.ext (by simp)
  simp only [e]
  split_ifs <;> first | rfl | omega

theorem lift_v (r : Fin pos.length) :
    lift (pos := pos) (neg := neg) p β (n + pos.length + r.val) =
      if h : ∃ zw : Fin n × Fin n, Realized pos neg p r true zw.1 zw.2 then (Classical.choose h).1.val
      else n + r.val := by
  unfold lift
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  have e : (⟨n + pos.length + r.val - n - pos.length, by omega⟩ : Fin pos.length) = r := Fin.ext (by simp; omega)
  simp only [e]
  split_ifs <;> first | rfl | omega

theorem lift_dummy (δ : Fin t) :
    lift (pos := pos) (neg := neg) p β (n + 2 * pos.length + δ.val) = ((β δ).val).val := by
  unfold lift
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  have e : (⟨n + 2 * pos.length + δ.val - n - 2 * pos.length, by omega⟩ : Fin t) = δ := Fin.ext (by simp; omega)
  rw [e]

theorem lift_u_some (r : Fin pos.length) (z w : Fin n) (h : Realized pos neg p r false z w) :
    lift (pos := pos) (neg := neg) p β (n + r.val) = z.val := by
  rw [lift_u hd hv β r]
  have ex : ∃ zw : Fin n × Fin n, Realized pos neg p r false zw.1 zw.2 := ⟨(z, w), h⟩
  rw [dif_pos ex]
  exact congrArg Fin.val (realized_unique hd hv (Classical.choose_spec ex) h).1

theorem lift_u_none (r : Fin pos.length) (h : ¬ ∃ zw : Fin n × Fin n, Realized pos neg p r false zw.1 zw.2) :
    lift (pos := pos) (neg := neg) p β (n + r.val) = n + pos.length + r.val := by
  rw [lift_u hd hv β r, dif_neg h]

theorem lift_v_some (r : Fin pos.length) (z w : Fin n) (h : Realized pos neg p r true z w) :
    lift (pos := pos) (neg := neg) p β (n + pos.length + r.val) = z.val := by
  rw [lift_v hd hv β r]
  have ex : ∃ zw : Fin n × Fin n, Realized pos neg p r true zw.1 zw.2 := ⟨(z, w), h⟩
  rw [dif_pos ex]
  exact congrArg Fin.val (realized_unique hd hv (Classical.choose_spec ex) h).1

theorem lift_v_none (r : Fin pos.length) (h : ¬ ∃ zw : Fin n × Fin n, Realized pos neg p r true zw.1 zw.2) :
    lift (pos := pos) (neg := neg) p β (n + pos.length + r.val) = n + r.val := by
  rw [lift_v hd hv β r, dif_neg h]

theorem none_iff (r : Fin pos.length) :
    (∃ zw : Fin n × Fin n, Realized pos neg p r false zw.1 zw.2) ↔
      (∃ zw : Fin n × Fin n, Realized pos neg p r true zw.1 zw.2) := by
  constructor
  · rintro ⟨⟨z, w⟩, h⟩; exact ⟨(w, z), h.symm hv⟩
  · rintro ⟨⟨z, w⟩, h⟩; exact ⟨(w, z), by simpa using h.symm hv⟩

end lift2

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section lift3

variable {n : ℕ} {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))}
variable {p : Equiv.Perm (Fin n)}

theorem outside_eq {R S : Finset (Fin n)} (hR : R.card = 3) (hS : S.card = 2) (hSR : S ⊆ R)
    {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hxS : x ∉ S) (hyS : y ∉ S) : x = y := by
  have h1 : (R \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hSR]; omega
  exact Finset.card_le_one.mp h1.le x (Finset.mem_sdiff.mpr ⟨hx, hxS⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)

theorem shared_pair {r q : Fin pos.length} (hp : partner pos r q) :
    ∃ a b : Fin n, a < b ∧ pos[r] ∩ pos[q] = {a, b} := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hp.2.2.2
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, he⟩
  · exact ⟨b, a, h, by rw [he, Finset.pair_comm]⟩

theorem block_direct (hd : Deg pos) (hv : VP pos neg p) {r q : Fin pos.length} (hrq : r < q)
    (hp : partner pos r q) {R : Finset (Fin n)} (hR : R = pos[r] ∨ R = pos[q]) {z w : Fin n}
    (hz : z ∈ R) (hw : w ∈ R) (hpw : p z = w) (hne : z ≠ w)
    (hno : ∀ (r' : Fin pos.length) (c : Bool), ¬ Realized pos neg p r' c z w) : blockEdge pos z w := by
  obtain ⟨a, b, hab, hS⟩ := shared_pair hp
  have hRc : R.card = 3 := by rcases hR with rfl | rfl; exact hp.1.1; exact hp.2.1.1
  have hSR : pos[r] ∩ pos[q] ⊆ R := by
    rcases hR with rfl | rfl; exact Finset.inter_subset_left; exact Finset.inter_subset_right
  have hS2 := hp.2.2.2
  have hRsub : R ⊆ pos[r] ∪ pos[q] := by
    rcases hR with rfl | rfl; exact Finset.subset_union_left; exact Finset.subset_union_right
  by_cases hzS : z ∈ pos[r] ∩ pos[q]
  · by_cases hwS : w ∈ pos[r] ∩ pos[q]
    · exfalso
      rw [hS] at hzS hwS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzS hwS
      rcases hzS with rfl | rfl <;> rcases hwS with rfl | rfl
      · exact hne rfl
      · exact hno r false (holder_realized hv hrq hp hab hS hpw)
      · have := holder_realized hv hrq hp hab hS (by rw [← hpw, hv.inv])
        exact hno r true (by simpa using this.symm hv)
      · exact hne rfl
    · exact ⟨r, q, hrq, hp, Or.inl ⟨hzS, Finset.mem_sdiff.mpr ⟨hRsub hw, hwS⟩⟩⟩
  · by_cases hwS : w ∈ pos[r] ∩ pos[q]
    · exact ⟨r, q, hrq, hp, Or.inr ⟨hwS, Finset.mem_sdiff.mpr ⟨hRsub hz, hzS⟩⟩⟩
    · exact absurd (outside_eq hRc hS2 hSR hz hw hzS hwS) hne

theorem row_forces (hv : VP pos neg p) {R S : Finset (Fin n)} (hRmem : R ∈ pos) (hR : R.card = 3)
    (hS : S.card = 2) (hSR : S ⊆ R) {z b : Fin n} (hzb : z ≠ b) (hSe : S = {z, b})
    (hzo : p z ∉ R ∨ p z = z) : p b ∈ R ∧ p b ∉ S := by
  have hzR : z ∈ R := hSR (by rw [hSe]; simp)
  have hbR : b ∈ R := hSR (by rw [hSe]; simp)
  obtain ⟨i, hi, hne, hpi⟩ := hv.hit R hRmem
  have nz : ∀ j, j ∈ R → j ≠ z → p j = z → False := by
    intro j hj hjz e
    have : p z = j := by rw [← e, hv.inv]
    rcases hzo with h | h
    · exact h (this ▸ hj)
    · exact hjz (this.symm.trans h)
  by_cases hiz : i = z
  · subst hiz
    rcases hzo with h | h
    · exact absurd hpi h
    · exact absurd h hne
  · by_cases hib : i = b
    · subst hib
      refine ⟨hpi, ?_⟩
      rw [hSe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => nz _ hi hzb.symm e, hne⟩
    · have hiS : i ∉ S := by rw [hSe]; simp [hiz, hib]
      have hpiS : p i ∈ S := by
        by_contra h
        exact hne (outside_eq hR hS hSR hpi hi h hiS)
      rw [hSe] at hpiS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpiS
      rcases hpiS with e | e
      · exact (nz i hi hiz e).elim
      · have : p b = i := by rw [← e, hv.inv]
        rw [this]; exact ⟨hi, hiS⟩

theorem shared_paired (hv : VP pos neg p) {r q : Fin pos.length} (hp : partner pos r q)
    {z : Fin n} (hzS : z ∈ pos[r] ∩ pos[q]) (hzo : (p z ∉ pos[r] ∧ p z ∉ pos[q]) ∨ p z = z) : False := by
  obtain ⟨a, b, hab, hS⟩ := shared_pair hp
  have hS2 := hp.2.2.2

  obtain ⟨b', hzb', hSe⟩ : ∃ b', z ≠ b' ∧ pos[r] ∩ pos[q] = {z, b'} := by
    rw [hS] at hzS ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl
    · exact ⟨b, hab.ne, rfl⟩
    · exact ⟨a, hab.ne', Finset.pair_comm _ _⟩
  have f1 := row_forces hv (List.getElem_mem _) hp.1.1 hS2 Finset.inter_subset_left hzb' hSe
    (by rcases hzo with h | h; exact Or.inl h.1; exact Or.inr h)
  have f2 := row_forces hv (List.getElem_mem _) hp.2.1.1 hS2 Finset.inter_subset_right hzb' hSe
    (by rcases hzo with h | h; exact Or.inl h.2; exact Or.inr h)
  exact f1.2 (Finset.mem_inter.mpr ⟨f1.1, f2.1⟩)

theorem inside_direct (hd : Deg pos) (hv : VP pos neg p) {z w : Fin n} (hpw : p z = w) (hne : z ≠ w)
    (hno : ∀ (r : Fin pos.length) (c : Bool), ¬ Realized pos neg p r c z w)
    (hin : insideActive pos z w) : blockEdge pos z w := by
  obtain ⟨r, hact, hz, hw⟩ := hin
  by_cases hs : single pos r
  · exfalso
    obtain ⟨z', w', hR⟩ := single_realized hv hs
    rcases same_pair hv hact.1.le hz hw hR.1.2.1 hR.2.1.2.1 hpw hR.2.2.1 hne hR.2.2.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · subst e1 e2; exact hno r false hR
    · subst e1 e2; exact hno r true (by simpa using hR.symm hv)
  · have hk : holder pos r ∨ second pos r := by
      by_contra h
      push_neg at h
      exact hs ⟨hact, h.1, h.2⟩
    rcases hk with ⟨q, hrq, hp⟩ | ⟨q, hqr, hp⟩
    · exact block_direct hd hv hrq hp (Or.inl rfl) hz hw hpw hne hno
    · exact block_direct hd hv hqr (partner_symm hp) (Or.inr rfl) hz hw hpw hne hno

theorem dlock_direct (hd : Deg pos) (hv : VP pos neg p) {z w : Fin n} (hpw : p z = w) (hne : z ≠ w)
    (hno : ∀ (r : Fin pos.length) (c : Bool), ¬ Realized pos neg p r c z w)
    (hdl : Dlock pos z) : blockEdge pos z w := by
  obtain ⟨r, q, hrq, hp, hzS⟩ := hdl
  have hwin : w ∈ pos[r] ∨ w ∈ pos[q] := by
    by_contra h
    push_neg at h
    exact shared_paired hv hp hzS (Or.inl ⟨by rw [hpw]; exact h.1, by rw [hpw]; exact h.2⟩)
  rcases hwin with h | h
  · exact block_direct hd hv hrq hp (Or.inl rfl) (Finset.mem_inter.mp hzS).1 h hpw hne hno
  · exact block_direct hd hv hrq hp (Or.inr rfl) (Finset.mem_inter.mp hzS).2 h hpw hne hno

theorem dum_ok (hv : VP pos neg p) {z : Fin n} (hz : p z = z) : ¬ forced pos z ∧ ¬ Dlock pos z := by
  constructor
  · rintro ⟨f, hf⟩
    have := hv.forced_eq hf
    rw [hz] at this
    exact hf.1 this
  · rintro ⟨r, q, -, hp, hzS⟩
    exact shared_paired hv hp hzS (Or.inr hz)

theorem direct_nameEdge (hd : Deg pos) (hv : VP pos neg p) {z w : Fin n} (hpw : p z = w) (hne : z ≠ w)
    (hno : ∀ (r : Fin pos.length) (c : Bool), ¬ Realized pos neg p r c z w) : nameEdge pos neg z w := by
  have hpz : p z ≠ z := by rw [hpw]; exact hne.symm
  have hpw' : p w = z := by rw [← hpw, hv.inv]
  have hno' : ∀ (r : Fin pos.length) (c : Bool), ¬ Realized pos neg p r c w z := by
    intro r c h
    exact hno r (!c) (h.symm hv)
  refine ⟨hpw ▸ hv.alw z hpz, ?_, ?_, fun h => dlock_direct hd hv hpw hne hno h,
    fun h => blockEdge_symm (dlock_direct hd hv hpw' hne.symm hno' h),
    fun h => inside_direct hd hv hpw hne hno h⟩
  · rintro ⟨f, hf⟩
    have := hv.forced_eq hf
    rw [hpw] at this
    subst this; exact hf
  · rintro ⟨f, hf⟩
    have := hv.forced_eq hf
    rw [hpw'] at this
    subst this; exact hf

end lift3

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section lift4

variable {n : ℕ} {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))}
variable {p : Equiv.Perm (Fin n)} {t : ℕ}

variable (hd : Deg pos) (hv : VP pos neg p) (β : Fin t ≃ {z : Fin n // p z = z})
include hd hv

theorem no_real_symm {z : Fin n} (hno : ∀ (r : Fin pos.length) (c : Bool), ¬ Realized pos neg p r c z (p z)) :
    ∀ (r : Fin pos.length) (c : Bool), ¬ Realized pos neg p r c (p z) (p (p z)) := by
  intro r c h
  rw [hv.inv] at h
  exact hno r (!c) (h.symm hv)

theorem lift_name (z : Fin n) :
    lift (pos := pos) (neg := neg) p β z.val < n + 2 * pos.length + t ∧
    lift (pos := pos) (neg := neg) p β z.val ≠ z.val ∧
    lift (pos := pos) (neg := neg) p β (lift (pos := pos) (neg := neg) p β z.val) = z.val ∧
    (z.val < lift (pos := pos) (neg := neg) p β z.val →
      adjN pos neg z.val (lift (pos := pos) (neg := neg) p β z.val)) := by
  by_cases hz : p z = z
  · have e := lift_fix hd hv β z hz
    set δ := β.symm ⟨z, hz⟩ with hδ
    have back : lift (pos := pos) (neg := neg) p β (n + 2 * pos.length + δ.val) = z.val := by
      have := lift_dummy hd hv β δ
      rw [this, hδ, Equiv.apply_symm_apply]
    refine ⟨by rw [e]; omega, by rw [e]; omega, by rw [e, back], fun _ => ?_⟩
    rw [e]
    unfold adjN
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    exact ⟨z.isLt, dum_ok hv hz⟩
  · by_cases hr : ∃ rc : Fin pos.length × Bool, Realized pos neg p rc.1 rc.2 z (p z)
    · obtain ⟨⟨r, c⟩, h⟩ := hr
      have e := lift_sel hd hv β z r c h
      cases c
      · simp only [Bool.false_eq_true, if_false] at e
        refine ⟨by rw [e]; omega, by rw [e]; omega, ?_, fun _ => ?_⟩
        · rw [e, lift_u_some hd hv β r z (p z) h]
        · rw [e]
          unfold adjN
          rw [dif_neg (by omega), dif_pos (by omega)]
          refine ⟨z.isLt, ?_⟩
          have : (⟨n + r.val - n, by omega⟩ : Fin pos.length) = r := Fin.ext (by simp)
          rw [this]; exact h.1
      · simp only [if_true] at e
        refine ⟨by rw [e]; omega, by rw [e]; omega, ?_, fun _ => ?_⟩
        · rw [e, lift_v_some hd hv β r z (p z) h]
        · rw [e]
          unfold adjN
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          left
          refine ⟨z.isLt, ?_⟩
          have : (⟨n + pos.length + r.val - n - pos.length, by omega⟩ : Fin pos.length) = r :=
            Fin.ext (by simp; omega)
          rw [this]; exact h.1
    · push_neg at hr
      have hno : ∀ (r : Fin pos.length) (c : Bool), ¬ Realized pos neg p r c z (p z) :=
        fun r c => hr (r, c)
      have e := lift_direct hd hv β z hz hno
      have hpz : p (p z) ≠ p z := by rw [hv.inv]; exact fun h => hz h.symm
      have e2 := lift_direct hd hv β (p z) hpz (no_real_symm hd hv hno)
      refine ⟨by rw [e]; omega, ?_, ?_, fun hlt => ?_⟩
      · rw [e]; exact fun h => hz (Fin.ext h)
      · rw [e, e2, hv.inv]
      · rw [e]
        unfold adjN
        rw [dif_pos (p z).isLt]
        refine ⟨z.isLt, ?_⟩
        have := direct_nameEdge hd hv rfl (fun h => hz h.symm) hno
        simpa using this

theorem lift_usel (r : Fin pos.length) :
    lift (pos := pos) (neg := neg) p β (n + r.val) < n + 2 * pos.length + t ∧
    lift (pos := pos) (neg := neg) p β (n + r.val) ≠ n + r.val ∧
    lift (pos := pos) (neg := neg) p β (lift (pos := pos) (neg := neg) p β (n + r.val)) = n + r.val ∧
    (n + r.val < lift (pos := pos) (neg := neg) p β (n + r.val) →
      adjN pos neg (n + r.val) (lift (pos := pos) (neg := neg) p β (n + r.val))) := by
  have hr := r.isLt
  by_cases hex : ∃ zw : Fin n × Fin n, Realized pos neg p r false zw.1 zw.2
  · obtain ⟨⟨z, w⟩, h⟩ := hex
    have e := lift_u_some hd hv β r z w h
    have h' : Realized pos neg p r false z (p z) := by rw [h.2.2.1]; exact h
    have e2 := lift_sel hd hv β z r false h'
    simp only [Bool.false_eq_true, if_false] at e2
    refine ⟨by rw [e]; omega, by rw [e]; omega, by rw [e, e2], fun hlt => ?_⟩
    rw [e] at hlt; omega
  · have e := lift_u_none hd hv β r hex
    have hex' : ¬ ∃ zw : Fin n × Fin n, Realized pos neg p r true zw.1 zw.2 := by
      rw [← none_iff hd hv]; exact hex
    have e2 := lift_v_none hd hv β r hex'
    refine ⟨by rw [e]; omega, by rw [e]; omega, by rw [e, e2], fun _ => ?_⟩
    rw [e]
    unfold adjN
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    right
    refine ⟨by omega, ?_⟩
    have : (⟨n + pos.length + r.val - n - pos.length, by omega⟩ : Fin pos.length) = r :=
      Fin.ext (by simp; omega)
    rw [this]
    intro hs
    obtain ⟨z, w, h⟩ := single_realized hv hs
    exact hex ⟨(z, w), h⟩

theorem lift_vsel (r : Fin pos.length) :
    lift (pos := pos) (neg := neg) p β (n + pos.length + r.val) < n + 2 * pos.length + t ∧
    lift (pos := pos) (neg := neg) p β (n + pos.length + r.val) ≠ n + pos.length + r.val ∧
    lift (pos := pos) (neg := neg) p β (lift (pos := pos) (neg := neg) p β (n + pos.length + r.val)) =
      n + pos.length + r.val ∧
    (n + pos.length + r.val < lift (pos := pos) (neg := neg) p β (n + pos.length + r.val) →
      adjN pos neg (n + pos.length + r.val) (lift (pos := pos) (neg := neg) p β (n + pos.length + r.val))) := by
  have hr := r.isLt
  by_cases hex : ∃ zw : Fin n × Fin n, Realized pos neg p r true zw.1 zw.2
  · obtain ⟨⟨z, w⟩, h⟩ := hex
    have e := lift_v_some hd hv β r z w h
    have h' : Realized pos neg p r true z (p z) := by rw [h.2.2.1]; exact h
    have e2 := lift_sel hd hv β z r true h'
    simp only [if_true] at e2
    refine ⟨by rw [e]; omega, by rw [e]; omega, by rw [e, e2], fun hlt => ?_⟩
    rw [e] at hlt; omega
  · have e := lift_v_none hd hv β r hex
    have hex' : ¬ ∃ zw : Fin n × Fin n, Realized pos neg p r false zw.1 zw.2 := by
      rw [none_iff hd hv]; exact hex
    have e2 := lift_u_none hd hv β r hex'
    refine ⟨by rw [e]; omega, by rw [e]; omega, by rw [e, e2], fun hlt => ?_⟩
    rw [e] at hlt; omega

theorem lift_dum (δ : Fin t) :
    lift (pos := pos) (neg := neg) p β (n + 2 * pos.length + δ.val) < n + 2 * pos.length + t ∧
    lift (pos := pos) (neg := neg) p β (n + 2 * pos.length + δ.val) ≠ n + 2 * pos.length + δ.val ∧
    lift (pos := pos) (neg := neg) p β (lift (pos := pos) (neg := neg) p β (n + 2 * pos.length + δ.val)) =
      n + 2 * pos.length + δ.val ∧
    (n + 2 * pos.length + δ.val < lift (pos := pos) (neg := neg) p β (n + 2 * pos.length + δ.val) →
      adjN pos neg (n + 2 * pos.length + δ.val)
        (lift (pos := pos) (neg := neg) p β (n + 2 * pos.length + δ.val))) := by
  have e := lift_dummy hd hv β δ
  have hz := (β δ).val.isLt
  have e2 := lift_fix hd hv β (β δ).val (β δ).property
  have e3 : β.symm ⟨(β δ).val, (β δ).property⟩ = δ := by simp
  rw [e3] at e2
  refine ⟨by rw [e]; omega, by rw [e]; omega, by rw [e, e2], fun hlt => ?_⟩
  rw [e] at hlt; omega

theorem lift_PM : PM pos neg t (lift (pos := pos) (neg := neg) p β) := by
  have all : ∀ a, a < n + 2 * pos.length + t →
      lift (pos := pos) (neg := neg) p β a < n + 2 * pos.length + t ∧
      lift (pos := pos) (neg := neg) p β a ≠ a ∧
      lift (pos := pos) (neg := neg) p β (lift (pos := pos) (neg := neg) p β a) = a ∧
      (a < lift (pos := pos) (neg := neg) p β a → adjN pos neg a (lift (pos := pos) (neg := neg) p β a)) := by
    intro a ha
    by_cases h1 : a < n
    · exact lift_name hd hv β ⟨a, h1⟩
    · by_cases h2 : a < n + pos.length
      · have := lift_usel hd hv β ⟨a - n, by omega⟩
        simp only [show n + (a - n) = a by omega] at this
        exact this
      · by_cases h3 : a < n + 2 * pos.length
        · have := lift_vsel hd hv β ⟨a - n - pos.length, by omega⟩
          simp only [show n + pos.length + (a - n - pos.length) = a by omega] at this
          exact this
        · have := lift_dum hd hv β ⟨a - n - 2 * pos.length, by omega⟩
          simp only [show n + 2 * pos.length + (a - n - 2 * pos.length) = a by omega] at this
          exact this
  exact ⟨fun a ha => (all a ha).2.2.1, fun a ha => (all a ha).1, fun a ha => (all a ha).2.1,
    fun a ha hlt => (all a ha).2.2.2 hlt⟩

theorem lift_nameOf (z : Fin n) :
    nameOf n pos.length (lift (pos := pos) (neg := neg) p β) z.val = (p z).val := by
  have hz := z.isLt
  by_cases hfix : p z = z
  · have e := lift_fix hd hv β z hfix
    have h1 : ¬ lift (pos := pos) (neg := neg) p β z.val < n := by rw [e]; omega
    have h2 : ¬ lift (pos := pos) (neg := neg) p β z.val < n + pos.length := by rw [e]; omega
    have h3 : ¬ lift (pos := pos) (neg := neg) p β z.val < n + 2 * pos.length := by rw [e]; omega
    simp only [nameOf, h1, h2, h3, if_false, hfix]
  · by_cases hr : ∃ rc : Fin pos.length × Bool, Realized pos neg p rc.1 rc.2 z (p z)
    · obtain ⟨⟨r, c⟩, h⟩ := hr
      have e := lift_sel hd hv β z r c h
      have hrl := r.isLt
      cases c
      · simp only [Bool.false_eq_true, if_false] at e
        have h1 : ¬ lift (pos := pos) (neg := neg) p β z.val < n := by rw [e]; omega
        have h2 : lift (pos := pos) (neg := neg) p β z.val < n + pos.length := by rw [e]; omega
        simp only [nameOf, h1, h2, if_false, if_true]
        rw [e, show n + r.val + pos.length = n + pos.length + r.val by omega]
        exact lift_v_some hd hv β r (p z) z (by simpa using h.symm hv)
      · simp only [if_true] at e
        have h1 : ¬ lift (pos := pos) (neg := neg) p β z.val < n := by rw [e]; omega
        have h2 : ¬ lift (pos := pos) (neg := neg) p β z.val < n + pos.length := by rw [e]; omega
        have h3 : lift (pos := pos) (neg := neg) p β z.val < n + 2 * pos.length := by rw [e]; omega
        simp only [nameOf, h1, h2, h3, if_false, if_true]
        rw [e, show n + pos.length + r.val - pos.length = n + r.val by omega]
        exact lift_u_some hd hv β r (p z) z (by simpa using h.symm hv)
    · push_neg at hr
      have e := lift_direct hd hv β z hfix (fun r c => hr (r, c))
      unfold nameOf
      rw [e, if_pos (p z).isLt]

end lift4

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Gad

open PEqualNP.Outside.L_meta_32581_aux Comb

section count

variable {n : ℕ} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) (t : ℕ)

open Classical

noncomputable def Gk (a b : Fin (n + 2 * pos.length + t)) : Bool := decide (adjN pos neg a.val b.val)

def Perfect (G : Fin (n + 2 * pos.length + t) → Fin (n + 2 * pos.length + t) → Bool)
    (P : Equiv.Perm (Fin (n + 2 * pos.length + t))) : Prop :=
  Function.Involutive P ∧ ∀ i, P i ≠ i ∧ G (min i (P i)) (max i (P i)) = true

variable {pos neg t}

def extF (P : Equiv.Perm (Fin (n + 2 * pos.length + t))) (a : ℕ) : ℕ :=
  if h : a < n + 2 * pos.length + t then (P ⟨a, h⟩).val else a

theorem extF_fin (P : Equiv.Perm (Fin (n + 2 * pos.length + t))) (a : Fin (n + 2 * pos.length + t)) :
    extF P a.val = (P a).val := by simp [extF, a.isLt]

theorem pm_of_perfect {P : Equiv.Perm (Fin (n + 2 * pos.length + t))} (h : Perfect pos t (Gk pos neg t) P) :
    PM pos neg t (extF P) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha hlt => ?_⟩
  · have e1 : extF P a = (P ⟨a, ha⟩).val := extF_fin P ⟨a, ha⟩
    rw [e1, extF_fin P (P ⟨a, ha⟩), h.1]
  · rw [extF_fin P ⟨a, ha⟩]; exact (P ⟨a, ha⟩).isLt
  · rw [extF_fin P ⟨a, ha⟩]; exact fun e => (h.2 ⟨a, ha⟩).1 (Fin.ext e)
  · rw [extF_fin P ⟨a, ha⟩] at hlt ⊢
    have hg := (h.2 ⟨a, ha⟩).2
    have hl : (⟨a, ha⟩ : Fin _) < P ⟨a, ha⟩ := hlt
    rw [min_eq_left hl.le, max_eq_right hl.le] at hg
    simpa [Gk] using hg

def permOf {f : ℕ → ℕ} (h : PM pos neg t f) : Equiv.Perm (Fin (n + 2 * pos.length + t)) :=
  Function.Involutive.toPerm (fun a => ⟨f a.val, h.lt a.val a.isLt⟩)
    (fun a => Fin.ext (by simp only; exact h.inv a.val a.isLt))

theorem permOf_apply {f : ℕ → ℕ} (h : PM pos neg t f) (a : Fin (n + 2 * pos.length + t)) :
    (permOf h a).val = f a.val := rfl

theorem perfect_of_pm {f : ℕ → ℕ} (h : PM pos neg t f) : Perfect pos t (Gk pos neg t) (permOf h) := by
  have hne : ∀ i, permOf h i ≠ i := fun i e =>
    h.ne i.val i.isLt (by have := congrArg Fin.val e; rwa [permOf_apply] at this)
  refine ⟨Function.Involutive.toPerm_involutive _, fun i => ⟨hne i, ?_⟩⟩
  rcases lt_or_gt_of_ne (hne i) with hl | hl
  · rw [min_eq_right hl.le, max_eq_left hl.le]
    have hl' : f i.val < i.val := hl
    have := h.edge (f i.val) (h.lt _ i.isLt) (by rw [h.inv _ i.isLt]; exact hl')
    rw [h.inv _ i.isLt] at this
    exact decide_eq_true this
  · rw [min_eq_left hl.le, max_eq_right hl.le]
    have hl' : i.val < f i.val := hl
    exact decide_eq_true (h.edge i.val i.isLt hl')

theorem extF_permOf {f : ℕ → ℕ} (h : PM pos neg t f) :
    ∀ a, a < n + 2 * pos.length + t → extF (permOf h) a = f a := by
  intro a ha
  rw [extF_fin (permOf h) ⟨a, ha⟩, permOf_apply]

theorem nameOf_congr {f g : ℕ → ℕ} (hfg : ∀ a, a < n + 2 * pos.length + t → f a = g a)
    (hf : ∀ a, a < n + 2 * pos.length + t → f a < n + 2 * pos.length + t) (z : ℕ) (hz : z < n) :
    nameOf n pos.length f z = nameOf n pos.length g z := by
  have hzk : z < n + 2 * pos.length + t := by omega
  have e0 := hfg z hzk
  unfold nameOf
  rw [← e0]
  split_ifs with h1 h2 h3
  · rfl
  · exact hfg _ (by omega)
  · exact hfg _ (by have := hf z hzk; omega)
  · rfl

variable (hd : Deg pos) {p : Equiv.Perm (Fin n)} (hv : VP pos neg p)

def Fib (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) (t : ℕ)
    (p : Equiv.Perm (Fin n)) : Type :=
  {P : Equiv.Perm (Fin (n + 2 * pos.length + t)) // Perfect pos t (Gk pos neg t) P ∧
    ∀ z : Fin n, nameOf n pos.length (extF P) z.val = (p z).val}

def dumName (P : Fib pos neg t p) (δ : Fin t) : {z : Fin n // p z = z} := by
  refine ⟨⟨extF P.1 (n + 2 * pos.length + δ.val), ?_⟩, ?_⟩
  · exact (dummy_mate (pm_of_perfect P.2.1) _ (by omega) (by omega)).1
  · have hPM := pm_of_perfect P.2.1
    obtain ⟨hz, -⟩ := dummy_mate hPM (n + 2 * pos.length + δ.val) (by omega) (by omega)
    have back := hPM.inv (n + 2 * pos.length + δ.val) (by omega)
    have hfix : nameOf n pos.length (extF P.1) (extF P.1 (n + 2 * pos.length + δ.val)) =
        extF P.1 (n + 2 * pos.length + δ.val) := (nameOf_fix hPM _ hz).mpr (by rw [back]; omega)
    have := P.2.2 ⟨_, hz⟩
    rw [hfix] at this
    exact (Fin.ext this).symm

include hd hv in
theorem dumName_bij (P : Fib pos neg t p) : Function.Bijective (dumName P) := by
  have hPM := pm_of_perfect P.2.1
  constructor
  · intro δ δ' e
    have := congrArg (fun x => x.val.val) e
    simp only [dumName] at this
    have h2 := congrArg (extF P.1) this
    rw [hPM.inv _ (by omega), hPM.inv _ (by omega)] at h2
    exact Fin.ext (by omega)
  · rintro ⟨z, hz⟩
    have hn := P.2.2 z
    rw [hz] at hn
    have hd' := (nameOf_fix hPM z.val z.isLt).mp hn
    have hlt := hPM.lt z.val (by omega)
    refine ⟨⟨extF P.1 z.val - n - 2 * pos.length, by omega⟩, ?_⟩
    apply Subtype.ext; apply Fin.ext
    simp only [dumName]
    rw [show n + 2 * pos.length + (extF P.1 z.val - n - 2 * pos.length) = extF P.1 z.val by omega]
    exact hPM.inv z.val (by omega)

include hd hv in

noncomputable def fibEquiv : Fib pos neg t p ≃ (Fin t ≃ {z : Fin n // p z = z}) where
  toFun P := Equiv.ofBijective (dumName P) (dumName_bij hd hv P)
  invFun β := ⟨permOf (lift_PM hd hv β), perfect_of_pm _, fun z => by
    have hPM := lift_PM hd hv β
    rw [nameOf_congr (extF_permOf hPM) (fun a ha => by rw [extF_permOf hPM a ha]; exact hPM.lt a ha)
      z.val z.isLt]
    exact lift_nameOf hd hv β z⟩
  left_inv P := by
    have hPM := pm_of_perfect P.2.1
    have hL := lift_PM hd hv (Equiv.ofBijective (dumName P) (dumName_bij hd hv P))
    apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
    rw [permOf_apply]
    have key := pm_unique hd hL hPM
      (fun z hz => by rw [lift_nameOf hd hv _ ⟨z, hz⟩, P.2.2 ⟨z, hz⟩])
      (fun d h1 h2 => by
        have := lift_dummy hd hv (Equiv.ofBijective (dumName P) (dumName_bij hd hv P))
          ⟨d - n - 2 * pos.length, by omega⟩
        rw [show n + 2 * pos.length + (d - n - 2 * pos.length) = d by omega] at this
        rw [this]
        simp only [Equiv.ofBijective_apply, dumName]
        rw [show n + 2 * pos.length + (d - n - 2 * pos.length) = d by omega])
      a.val a.isLt
    rw [key, extF_fin]
  right_inv β := by
    apply Equiv.ext; intro δ; apply Subtype.ext; apply Fin.ext
    simp only [Equiv.ofBijective_apply, dumName]
    rw [extF_permOf _ _ (by omega)]
    exact lift_dummy hd hv β δ

include hd hv in

theorem fib_card (hfix : Fintype.card {z : Fin n // p z = z} = t) :
    Nat.card (Fib pos neg t p) = t.factorial := by
  rw [Nat.card_congr (fibEquiv hd hv)]
  have e : Fin t ≃ {z : Fin n // p z = z} := Fintype.equivOfCardEq (by rw [hfix, Fintype.card_fin])
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]

end count

end PEqualNP.Outside.L_meta_32581_aux.Gad

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal

inductive Bd | N | P | Q

inductive Fo
  | tt | ff
  | not : Fo → Fo
  | and : Fo → Fo → Fo
  | or : Fo → Fo → Fo
  | ex : Bd → ℕ → Fo → Fo
  | lt : ℕ → ℕ → Fo
  | ltLin : ℕ → ℕ → ℕ → ℕ → Fo
  | eqLin : ℕ → ℕ → ℕ → ℕ → ℕ → Fo
  | twoS : Fo
  | inP : ℕ → ℕ → Fo
  | inA : ℕ → ℕ → Fo
  | inB : ℕ → ℕ → Fo
  | cardP : ℕ → ℕ → Fo
  | cardPP : ℕ → ℕ → ℕ → Fo
  | rankP : ℕ → ℕ → ℕ → Fo
  | rankPP : ℕ → ℕ → ℕ → ℕ → Fo
  | eqRow : ℕ → ℕ → Fo

section sem

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

def bd : Bd → ℕ
  | .N => n
  | .P => pos.length
  | .Q => neg.length

def eval : (ℕ → ℕ) → Fo → Prop
  | _, .tt => True
  | _, .ff => False
  | ν, .not φ => ¬ eval ν φ
  | ν, .and φ ψ => eval ν φ ∧ eval ν ψ
  | ν, .or φ ψ => eval ν φ ∨ eval ν ψ
  | ν, .ex b x φ => ∃ v < bd pos neg b, eval (Function.update ν x v) φ
  | ν, .lt x y => ν x < ν y
  | ν, .ltLin x a b c => ν x < a * n + b * pos.length + c
  | ν, .eqLin x a b c y => ν x + (a * n + b * pos.length + c) = ν y
  | _, .twoS => 2 * s ≤ n
  | ν, .inP i r => ∃ hi : ν i < n, ∃ hr : ν r < pos.length, (⟨ν i, hi⟩ : Fin n) ∈ pos[ν r]
  | ν, .inA i q => ∃ hi : ν i < n, ∃ hq : ν q < neg.length, (⟨ν i, hi⟩ : Fin n) ∈ (neg[ν q]).1
  | ν, .inB i q => ∃ hi : ν i < n, ∃ hq : ν q < neg.length, (⟨ν i, hi⟩ : Fin n) ∈ (neg[ν q]).2
  | ν, .cardP r k => ∃ hr : ν r < pos.length, (pos[ν r]).card = k
  | ν, .cardPP r q k => ∃ hr : ν r < pos.length, ∃ hq : ν q < pos.length, (pos[ν r] ∩ pos[ν q]).card = k
  | ν, .rankP r z k => ∃ hr : ν r < pos.length, ∃ hz : ν z < n, Gad.rank pos[ν r] ⟨ν z, hz⟩ = k
  | ν, .rankPP r q z k => ∃ hr : ν r < pos.length, ∃ hq : ν q < pos.length, ∃ hz : ν z < n,
      Gad.rank (pos[ν r] ∩ pos[ν q]) ⟨ν z, hz⟩ = k
  | ν, .eqRow q r => ∃ hq : ν q < pos.length, ∃ hr : ν r < pos.length, pos[ν q] = pos[ν r]

end sem

def outerN : ℕ → Expr → Expr
  | 0, e => e
  | k+1, e => Expr.outer (outerN k e)

def envOf (input : Bits) : List ℕ → Bits
  | [] => pairB [] input
  | v :: vs => pairB (envOf input vs) (un v)

theorem outerN_run (input : Bits) (e : Expr) : ∀ (k : ℕ) (vs : List ℕ), k ≤ vs.length →
    (outerN k e).run (envOf input vs) = e.run (envOf input (vs.drop k)) := by
  intro k
  induction k with
  | zero => intro vs _; rfl
  | succ k ih =>
    intro vs hk
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      simp only [outerN, Expr.run, envOf, unpairB_pairB, List.drop_succ_cons]
      exact ih vs (by simp at hk; omega)

theorem var_run (input : Bits) (vs : List ℕ) (k : ℕ) (hk : k < vs.length) :
    (outerN k Expr.arg).run (envOf input vs) = un vs[k] := by
  rw [outerN_run input _ k vs hk.le]
  rw [List.drop_eq_getElem_cons hk]
  simp only [envOf, Expr.run, unpairB_pairB]

theorem in_run (input : Bits) (vs : List ℕ) :
    (outerN vs.length Expr.arg).run (envOf input vs) = input := by
  rw [outerN_run input _ _ vs le_rfl, List.drop_length]
  simp only [envOf, Expr.run, unpairB_pairB]

def rep : ℕ → Expr → Expr
  | 0, _ => .lit []
  | k+1, e => (rep k e).append e

def lin (IN : Expr) (a b c : ℕ) : Expr := ((rep a (readN IN)).append (rep b (readP IN))).append (.lit (un c))

def eqE (a b : Expr) : Expr := (a.lt b).bnot.band (b.lt a).bnot

def xorE (a b : Expr) : Expr := (a.band b.bnot).bor (a.bnot.band b)

def bdE (IN : Expr) : Bd → Expr
  | .N => readN IN
  | .P => readP IN
  | .Q => readQ IN

def compile (ctx : List ℕ) : Fo → Expr
  | .tt => .lit [true]
  | .ff => .lit []
  | .not φ => (compile ctx φ).bnot
  | .and φ ψ => (compile ctx φ).band (compile ctx ψ)
  | .or φ ψ => (compile ctx φ).bor (compile ctx ψ)
  | .ex b x φ => (bdE (outerN ctx.length .arg) b).any (compile (x :: ctx) φ)
  | .lt x y => (outerN (ctx.idxOf x) .arg).lt (outerN (ctx.idxOf y) .arg)
  | .ltLin x a b c => (outerN (ctx.idxOf x) .arg).lt (lin (outerN ctx.length .arg) a b c)
  | .eqLin x a b c y =>
      eqE ((outerN (ctx.idxOf x) .arg).append (lin (outerN ctx.length .arg) a b c)) (outerN (ctx.idxOf y) .arg)
  | .twoS => ((readS (outerN ctx.length .arg)).append (readS (outerN ctx.length .arg))).lt
      ((readN (outerN ctx.length .arg)).append (.lit [true]))
  | .inP i r => ((outerN (ctx.idxOf i) .arg).lt (readN (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
        ((outerN (ctx.idxOf i) .arg).get (posBank (outerN ctx.length .arg) (outerN (ctx.idxOf r) .arg))))
  | .inA i q => ((outerN (ctx.idxOf i) .arg).lt (readN (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf q) .arg).lt (readQ (outerN ctx.length .arg))).band
        ((outerN (ctx.idxOf i) .arg).get (negA (outerN ctx.length .arg) (outerN (ctx.idxOf q) .arg))))
  | .inB i q => ((outerN (ctx.idxOf i) .arg).lt (readN (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf q) .arg).lt (readQ (outerN ctx.length .arg))).band
        ((outerN (ctx.idxOf i) .arg).get (negB (outerN ctx.length .arg) (outerN (ctx.idxOf q) .arg))))
  | .cardP r k => ((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      (eqE (.map (.lit [true]) (readN (outerN ctx.length .arg))
        (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg)))) (.lit (un k)))
  | .cardPP r q k => ((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf q) .arg).lt (readP (outerN ctx.length .arg))).band
      (eqE (.map (.lit [true]) (readN (outerN ctx.length .arg))
        ((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg))))) (.lit (un k))))
  | .rankP r z k => ((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf z) .arg).lt (readN (outerN ctx.length .arg))).band
      (eqE (.map (.lit [true]) (readN (outerN ctx.length .arg))
        ((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
          (Expr.arg.lt (outerN (ctx.idxOf z + 1) .arg)))) (.lit (un k))))
  | .rankPP r q z k => ((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf q) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf z) .arg).lt (readN (outerN ctx.length .arg))).band
      (eqE (.map (.lit [true]) (readN (outerN ctx.length .arg))
        (((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg)))).band
          (Expr.arg.lt (outerN (ctx.idxOf z + 1) .arg)))) (.lit (un k)))))
  | .eqRow q r => ((outerN (ctx.idxOf q) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      ((readN (outerN ctx.length .arg)).any
        (xorE (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg)))
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))))).bnot)

def wf : List ℕ → Fo → Bool
  | _, .tt | _, .ff | _, .twoS => true
  | ctx, .not φ => wf ctx φ
  | ctx, .and φ ψ | ctx, .or φ ψ => wf ctx φ && wf ctx ψ
  | ctx, .ex _ x φ => !(ctx.contains x) && wf (x :: ctx) φ
  | ctx, .lt x y | ctx, .eqLin x _ _ _ y | ctx, .inP x y | ctx, .inA x y | ctx, .inB x y
  | ctx, .cardPP x y _ | ctx, .rankP x y _ | ctx, .eqRow x y => ctx.contains x && ctx.contains y
  | ctx, .ltLin x _ _ _ | ctx, .cardP x _ => ctx.contains x
  | ctx, .rankPP x y z _ => ctx.contains x && ctx.contains y && ctx.contains z

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal

theorem rep_length (e : Expr) (env : Bits) : ∀ k, ((rep k e).run env).length = k * (e.run env).length
  | 0 => by simp [rep, Expr.run]
  | k+1 => by simp only [rep, Expr.run, List.length_append, rep_length e env k]; ring

theorem truth_eqE (a b : Expr) (env : Bits) : truth (eqE a b) env ↔ (a.run env).length = (b.run env).length := by
  rw [eqE, truth_and, truth_not, truth_not, truth_lt, truth_lt]; omega

theorem truth_xorE (a b : Expr) (env : Bits) : truth (xorE a b) env ↔ ¬ (truth a env ↔ truth b env) := by
  rw [xorE, truth_or, truth_and, truth_and, truth_not, truth_not]; tauto

theorem count_filter_fin {n : ℕ} (S : Finset (Fin n)) (p : ℕ → Bool)
    (hp : ∀ i (h : i < n), p i = decide ((⟨i, h⟩ : Fin n) ∈ S)) :
    ((List.range n).filter p).length = S.card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  refine Finset.card_bij (fun i hi => ⟨i, by simp at hi; exact hi.1⟩) ?_ ?_ ?_
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    have h2 := hi.2
    rw [hp i hi.1] at h2
    exact of_decide_eq_true h2
  · intro a _ b _ h; simpa using h
  · intro x hx
    refine ⟨x.val, ?_, rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨x.isLt, by rw [hp x.val x.isLt]; simpa using hx⟩

section ok

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
  (tail : Bits)

theorem var_ctx (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (x : ℕ) (hx : x ∈ ctx) :
    (outerN (ctx.idxOf x) Expr.arg).run (envOf input (ctx.map ν)) = un (ν x) := by
  have hl : ctx.idxOf x < (ctx.map ν).length := by simpa using List.idxOf_lt_length_of_mem hx
  rw [var_run input _ _ hl, List.getElem_map, List.getElem_idxOf]

theorem var_ctx1 (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (i x : ℕ) (hx : x ∈ ctx) :
    (outerN (ctx.idxOf x + 1) Expr.arg).run (envOf input (i :: ctx.map ν)) = un (ν x) := by
  have hl : ctx.idxOf x + 1 < (i :: ctx.map ν).length := by simpa using List.idxOf_lt_length_of_mem hx
  rw [var_run input _ _ hl]
  simp [List.getElem_idxOf]

theorem in_ctx (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) :
    (outerN ctx.length Expr.arg).run (envOf input (ctx.map ν)) = input := by
  have := in_run input (ctx.map ν)
  rwa [List.length_map] at this

theorem in_ctx1 (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (i : ℕ) :
    (outerN (ctx.length + 1) Expr.arg).run (envOf input (i :: ctx.map ν)) = input := by
  have := in_run input (i :: ctx.map ν)
  rwa [List.length_cons, List.length_map] at this

end ok

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal

section ok2

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
  (tail : Bits)

theorem contains_mem {ctx : List ℕ} {x : ℕ} (h : ctx.contains x = true) : x ∈ ctx := by
  simpa using h

theorem mem_body (input : Bits) (hin : input = packedInput s pos neg tail) (ctx : List ℕ) (ν : ℕ → ℕ)
    (r : ℕ) (hr : r ∈ ctx) (hrl : ν r < pos.length) (i : ℕ) (hi : i < n) :
    truth (Expr.arg.get (posBank (outerN (ctx.length+1) Expr.arg) (outerN (ctx.idxOf r + 1) Expr.arg)))
      (pairB (envOf input (ctx.map ν)) (un i)) ↔ (⟨i, hi⟩ : Fin n) ∈ pos[ν r] := by
  have e : pairB (envOf input (ctx.map ν)) (un i) = envOf input (i :: ctx.map ν) := rfl
  rw [e]
  exact posGet s pos neg tail _ _ _ _ ⟨ν r, hrl⟩ ⟨i, hi⟩ ((in_ctx1 input ctx ν i).trans hin)
    (var_ctx1 input ctx ν i r hr) (by rw [← e]; simp only [Expr.run, unpairB_pairB])

theorem lt_body (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (z : ℕ) (hz : z ∈ ctx) (i : ℕ) :
    truth (Expr.arg.lt (outerN (ctx.idxOf z + 1) Expr.arg)) (pairB (envOf input (ctx.map ν)) (un i)) ↔
      i < ν z := by
  have e : pairB (envOf input (ctx.map ν)) (un i) = envOf input (i :: ctx.map ν) := rfl
  rw [truth_lt, e, var_ctx1 input ctx ν i z hz]
  simp only [envOf, Expr.run, unpairB_pairB, un_length]

theorem count_body (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (body : Expr) (hb : IsFlag body)
    (cnt : Expr) (hc : cnt.run (envOf input (ctx.map ν)) = un n) (S : Finset (Fin n))
    (hS : ∀ i (hi : i < n), truth body (pairB (envOf input (ctx.map ν)) (un i)) ↔ (⟨i, hi⟩ : Fin n) ∈ S) :
    ((Expr.map (.lit [true]) cnt body).run (envOf input (ctx.map ν))).length = S.card := by
  rw [map_flags _ _ hb, un_length, hc, un_length]
  apply count_filter_fin
  intro i hi
  apply decide_eq_decide.mpr
  exact hS i hi

theorem compile_ok (input : Bits) (hin : input = packedInput s pos neg tail) :
    ∀ (φ : Fo) (ctx : List ℕ) (ν : ℕ → ℕ), wf ctx φ = true →
      (truth (compile ctx φ) (envOf input (ctx.map ν)) ↔ eval s pos neg ν φ) := by
  intro φ
  induction φ with
  | tt => intro ctx ν _; simp [compile, eval, truth, Expr.run]
  | ff => intro ctx ν _; simp [compile, eval, truth, Expr.run]
  | not φ ih =>
    intro ctx ν hw
    simp only [compile, eval, truth_not]
    rw [ih ctx ν hw]
  | and φ ψ ih1 ih2 =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    simp only [compile, eval, truth_and]
    rw [ih1 ctx ν hw.1, ih2 ctx ν hw.2]
  | or φ ψ ih1 ih2 =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    simp only [compile, eval, truth_or]
    rw [ih1 ctx ν hw.1, ih2 ctx ν hw.2]
  | ex b x φ ih =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true, Bool.not_eq_true'] at hw
    have hx : x ∉ ctx := fun h => by rw [List.contains_iff_mem.mpr h] at hw; exact Bool.noConfusion hw.1
    have hIN := in_ctx input ctx ν
    obtain ⟨hs, hn, hp, -, hq, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    simp only [compile, eval]
    rw [truth_any]
    have hb : ((bdE (outerN ctx.length Expr.arg) b).run (envOf input (ctx.map ν))).length = bd pos neg b := by
      cases b <;> simp [bdE, bd, hn, hp, hq]
    rw [hb]
    apply exists_congr; intro v; apply and_congr_right; intro _
    have he : pairB (envOf input (ctx.map ν)) (un v) =
        envOf input ((x :: ctx).map (Function.update ν x v)) := by
      simp only [List.map_cons, Function.update_self, envOf]
      congr 2
      apply List.map_congr_left
      intro y hy
      rw [Function.update_of_ne (fun (e : y = x) => hx (e ▸ hy))]
    rw [he]
    exact ih (x :: ctx) _ hw.2
  | lt x y =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    simp only [compile, eval, truth_lt, var_ctx input ctx ν x (contains_mem hw.1),
      var_ctx input ctx ν y (contains_mem hw.2), un_length]
  | ltLin x a b c =>
    intro ctx ν hw
    simp only [wf] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    simp only [compile, eval, truth_lt, var_ctx input ctx ν x (contains_mem hw), un_length, lin, Expr.run,
      List.length_append, rep_length, hn, hp]
  | eqLin x a b c y =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    simp only [compile, eval, truth_eqE, var_ctx input ctx ν x (contains_mem hw.1),
      var_ctx input ctx ν y (contains_mem hw.2), un_length, lin, Expr.run, List.length_append, rep_length,
      hn, hp]
  | twoS =>
    intro ctx ν _
    have hIN := in_ctx input ctx ν
    obtain ⟨hs, hn, -, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    simp only [compile, eval, truth_lt, Expr.run, List.length_append, hs, hn, un_length]
    simp; omega
  | inP i r =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vi := var_ctx input ctx ν i (contains_mem hw.1)
    have vr := var_ctx input ctx ν r (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, vi, vr, hn, hp, un_length]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (posGet s pos neg tail _ _ _ _ ⟨ν r, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vr vi).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (posGet s pos neg tail _ _ _ _ ⟨ν r, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vr vi).mpr h3⟩
  | inA i q =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, -, -, hq, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vi := var_ctx input ctx ν i (contains_mem hw.1)
    have vq := var_ctx input ctx ν q (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, vi, vq, hn, hq, un_length]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ((negGet s pos neg tail _ _ _ _ ⟨ν q, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vq vi).1).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ((negGet s pos neg tail _ _ _ _ ⟨ν q, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vq vi).1).mpr h3⟩
  | inB i q =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, -, -, hq, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vi := var_ctx input ctx ν i (contains_mem hw.1)
    have vq := var_ctx input ctx ν q (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, vi, vq, hn, hq, un_length]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ((negGet s pos neg tail _ _ _ _ ⟨ν q, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vq vi).2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ((negGet s pos neg tail _ _ _ _ ⟨ν q, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vq vi).2).mpr h3⟩
  | cardP r k =>
    intro ctx ν hw
    simp only [wf] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vr := var_ctx input ctx ν r (contains_mem hw)
    simp only [compile, eval, truth_and, truth_lt, truth_eqE, vr, hp, un_length]
    have key : ∀ (h1 : ν r < pos.length),
        ((Expr.map (.lit [true]) (readN (outerN ctx.length .arg))
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg)))).run
          (envOf input (ctx.map ν))).length = (pos[ν r]).card := by
      intro h1
      exact count_body input ctx ν _ (isFlag_get _ _) _ hn _
        (fun i hi => mem_body s pos neg tail input hin ctx ν r (contains_mem hw) h1 i hi)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [key h1] at h2; simpa [Expr.run] using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [key h1]; simpa [Expr.run] using h2⟩
  | cardPP r q k =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vr := var_ctx input ctx ν r (contains_mem hw.1)
    have vq := var_ctx input ctx ν q (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, truth_eqE, vr, vq, hp, un_length]
    have key : ∀ (h1 : ν r < pos.length) (h2 : ν q < pos.length),
        ((Expr.map (.lit [true]) (readN (outerN ctx.length .arg))
          ((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
            (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg))))).run
          (envOf input (ctx.map ν))).length = (pos[ν r] ∩ pos[ν q]).card := by
      intro h1 h2
      refine count_body input ctx ν _ (isFlag_and _ _) _ hn _ (fun i hi => ?_)
      rw [truth_and, mem_body s pos neg tail input hin ctx ν r (contains_mem hw.1) h1 i hi,
        mem_body s pos neg tail input hin ctx ν q (contains_mem hw.2) h2 i hi, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [key h1 h2] at h3; simpa [Expr.run] using h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [key h1 h2]; simpa [Expr.run] using h3⟩
  | rankP r z k =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vr := var_ctx input ctx ν r (contains_mem hw.1)
    have vz := var_ctx input ctx ν z (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, truth_eqE, vr, vz, hp, hn, un_length]
    have key : ∀ (h1 : ν r < pos.length) (h2 : ν z < n),
        ((Expr.map (.lit [true]) (readN (outerN ctx.length .arg))
          ((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
            (Expr.arg.lt (outerN (ctx.idxOf z + 1) .arg)))).run
          (envOf input (ctx.map ν))).length = Gad.rank pos[ν r] ⟨ν z, h2⟩ := by
      intro h1 h2
      refine count_body input ctx ν _ (isFlag_and _ _) _ hn _ (fun i hi => ?_)
      rw [truth_and, mem_body s pos neg tail input hin ctx ν r (contains_mem hw.1) h1 i hi,
        lt_body input ctx ν z (contains_mem hw.2) i, Finset.mem_filter]
      simp [Fin.lt_def]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [key h1 h2] at h3; simpa [Expr.run] using h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [key h1 h2]; simpa [Expr.run] using h3⟩
  | rankPP r q z k =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vr := var_ctx input ctx ν r (contains_mem hw.1.1)
    have vq := var_ctx input ctx ν q (contains_mem hw.1.2)
    have vz := var_ctx input ctx ν z (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, truth_eqE, vr, vq, vz, hp, hn, un_length]
    have key : ∀ (h1 : ν r < pos.length) (h2 : ν q < pos.length) (h3 : ν z < n),
        ((Expr.map (.lit [true]) (readN (outerN ctx.length .arg))
          (((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
            (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg)))).band
            (Expr.arg.lt (outerN (ctx.idxOf z + 1) .arg)))).run
          (envOf input (ctx.map ν))).length = Gad.rank (pos[ν r] ∩ pos[ν q]) ⟨ν z, h3⟩ := by
      intro h1 h2 h3
      refine count_body input ctx ν _ (isFlag_and _ _) _ hn _ (fun i hi => ?_)
      rw [truth_and, truth_and, mem_body s pos neg tail input hin ctx ν r (contains_mem hw.1.1) h1 i hi,
        mem_body s pos neg tail input hin ctx ν q (contains_mem hw.1.2) h2 i hi,
        lt_body input ctx ν z (contains_mem hw.2) i, Finset.mem_filter, Finset.mem_inter]
      simp [Fin.lt_def]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by rw [key h1 h2 h3] at h4; simpa [Expr.run] using h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by rw [key h1 h2 h3]; simpa [Expr.run] using h4⟩
  | eqRow q r =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vq := var_ctx input ctx ν q (contains_mem hw.1)
    have vr := var_ctx input ctx ν r (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, truth_not, vr, vq, hp, un_length]
    rw [truth_any, hn, un_length]
    have key : ∀ (h1 : ν q < pos.length) (h2 : ν r < pos.length),
        (¬ ∃ i < n, truth (xorE (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg)))
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))))
          (pairB (envOf input (ctx.map ν)) (un i))) ↔ pos[ν q] = pos[ν r] := by
      intro h1 h2
      constructor
      · intro h
        ext a
        by_contra hne
        apply h
        refine ⟨a.val, a.isLt, ?_⟩
        rw [truth_xorE, mem_body s pos neg tail input hin ctx ν q (contains_mem hw.1) h1 a.val a.isLt,
          mem_body s pos neg tail input hin ctx ν r (contains_mem hw.2) h2 a.val a.isLt]
        exact hne
      · rintro he ⟨i, hi, hx⟩
        rw [truth_xorE, mem_body s pos neg tail input hin ctx ν q (contains_mem hw.1) h1 i hi,
          mem_body s pos neg tail input hin ctx ν r (contains_mem hw.2) h2 i hi, he] at hx
        exact hx Iff.rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (key h1 h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (key h1 h2).mpr h3⟩

end ok2

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Gad

def neF (x y : ℕ) : Fo := .or (.lt x y) (.lt y x)
def imp (a b : Fo) : Fo := .or (.not a) b
def inS (i r q : ℕ) : Fo := .and (.inP i r) (.inP i q)
def inX (j r q : ℕ) : Fo := .and (.or (.inP j r) (.inP j q)) (.not (inS j r q))

def allowedF (i j m : ℕ) : Fo :=
  .and (neF i j) (.not (.ex .Q m (.or (.and (.inA i m) (.inA j m)) (.and (.inB i m) (.inB j m)))))

def forcedWithF (a b m : ℕ) : Fo := .and (neF a b) (.ex .P m (.and (.cardP m 2) (.and (.inP a m) (.inP b m))))
def forcedF (a m : ℕ) : Fo := .ex .N m (forcedWithF a m (m+1))
def hasPosPairF (r m : ℕ) : Fo :=
  .ex .N m (.ex .N (m+1) (.and (forcedWithF m (m+1) (m+2)) (.and (.inP m r) (.inP (m+1) r))))
def activeF (r m : ℕ) : Fo :=
  .and (.cardP r 3) (.and (.not (.ex .P m (.and (.lt m r) (.eqRow m r)))) (.not (hasPosPairF r (m+1))))
def partnerF (r q m : ℕ) : Fo := .and (activeF r m) (.and (activeF q m) (.and (neF r q) (.cardPP r q 2)))
def holderF (r m : ℕ) : Fo := .ex .P m (.and (.lt r m) (partnerF r m (m+1)))
def secondF (r m : ℕ) : Fo := .ex .P m (.and (.lt m r) (partnerF r m (m+1)))
def singleF (r m : ℕ) : Fo := .and (activeF r m) (.and (.not (holderF r m)) (.not (secondF r m)))
def dlockF (a m : ℕ) : Fo :=
  .ex .P m (.ex .P (m+1) (.and (.lt m (m+1)) (.and (partnerF m (m+1) (m+2)) (inS a m (m+1)))))
def blockEdgeF (i j m : ℕ) : Fo :=
  .ex .P m (.ex .P (m+1) (.and (.lt m (m+1)) (.and (partnerF m (m+1) (m+2))
    (.or (.and (inS i m (m+1)) (inX j m (m+1))) (.and (inS j m (m+1)) (inX i m (m+1)))))))
def insideActiveF (i j m : ℕ) : Fo := .ex .P m (.and (activeF m (m+1)) (.and (.inP i m) (.inP j m)))
def nameEdgeF (i j m : ℕ) : Fo :=
  .and (allowedF i j m) (.and (imp (forcedF i m) (forcedWithF i j m)) (.and (imp (forcedF j m) (forcedWithF j i m))
    (.and (imp (dlockF i m) (blockEdgeF i j m)) (.and (imp (dlockF j m) (blockEdgeF i j m))
      (imp (insideActiveF i j m) (blockEdgeF i j m))))))
def bitF (r a b m : ℕ) : Fo :=
  .ex .N m (.ex .N (m+1) (.and (.inP m r) (.and (.inP (m+1) r) (.and (.rankP r m a) (.and (.rankP r (m+1) b)
    (allowedF m (m+1) (m+2)))))))
def litF : Bool → Fo → Fo
  | true, φ => φ
  | false, φ => .not φ
def condF : Bool → Fo → Fo
  | true, φ => φ
  | false, _ => .ff
def patF (r m : ℕ) (b01 b02 b12 : Bool) : Fo :=
  .and (litF b01 (bitF r 0 1 m)) (.and (litF b02 (bitF r 0 2 m)) (litF b12 (bitF r 1 2 m)))
def ksF (c b01 b02 b12 : Bool) (r z : ℕ) : Fo :=
  .or (condF (tab c b01 b02 b12 0) (.rankP r z 0)) (.or (condF (tab c b01 b02 b12 1) (.rankP r z 1))
    (condF (tab c b01 b02 b12 2) (.rankP r z 2)))
def tabF (c : Bool) (r z m : ℕ) : Fo :=
  [(true, true, true), (true, true, false), (true, false, true), (true, false, false),
   (false, true, true), (false, true, false), (false, false, true), (false, false, false)].foldr
    (fun bb acc => .or (.and (patF r m bb.1 bb.2.1 bb.2.2) (ksF c bb.1 bb.2.1 bb.2.2 r z)) acc) .ff
def blkF (r q m : ℕ) : Fo :=
  .ex .N m (.ex .N (m+1) (.and (inS m r q) (.and (inS (m+1) r q) (allowedF m (m+1) (m+2)))))
def holdF (r : ℕ) (c : Bool) (z m : ℕ) : Fo :=
  .ex .P m (.and (.lt r m) (.and (partnerF r m (m+1)) (.and (inS z r m)
    (.and (.rankPP r m z (if c then 1 else 0)) (blkF r m (m+1))))))
def selAdjF (r : ℕ) (c : Bool) (z m : ℕ) : Fo :=
  .and (.not (forcedF z m)) (.and (.inP z r) (.or (.and (singleF r m) (tabF c r z m)) (holdF r c z m)))
def selPairF (r m : ℕ) : Fo := .not (singleF r m)
def dumEdgeF (z m : ℕ) : Fo := .and (.not (forcedF z m)) (.not (dlockF z m))

def cellF : Fo :=
  .or (.and (.ltLin 0 1 0 0) (.and (.ltLin 1 1 0 0) (nameEdgeF 1 0 2)))
  (.or (.and (.not (.ltLin 0 1 0 0)) (.and (.ltLin 0 1 1 0) (.and (.ltLin 1 1 0 0)
      (.ex .P 2 (.and (.eqLin 2 1 0 0 0) (selAdjF 2 false 1 3))))))
  (.or (.and (.not (.ltLin 0 1 1 0)) (.and (.ltLin 0 1 2 0)
      (.or (.and (.ltLin 1 1 0 0) (.ex .P 2 (.and (.eqLin 2 1 1 0 0) (selAdjF 2 true 1 3))))
        (.ex .P 2 (.and (.eqLin 2 1 1 0 0) (.and (.eqLin 1 0 1 0 0) (selPairF 2 3)))))))
    (.and (.not (.ltLin 0 1 2 0)) (.and (.ltLin 1 1 0 0) (dumEdgeF 1 2)))))

def feasF : Fo :=
  .and (.not (.ex .P 0 (.or (.cardP 0 0) (.cardP 0 1))))
    (.and (.not (.ex .Q 0 (.ex .N 1 (.and (.inA 1 0) (.inB 1 0)))))
      (.and .twoS (.not (.ex .N 0 (.ex .N 1 (.ex .N 2 (.and (forcedWithF 0 1 3) (.and (forcedWithF 0 2 3) (neF 1 2)))))))))

theorem cellF_wf : wf [0, 1] cellF = true := by decide
theorem feasF_wf : wf [] feasF = true := by decide

section sem

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

theorem eval_neF (ν : ℕ → ℕ) (x y : ℕ) : eval s pos neg ν (neF x y) ↔ ν x ≠ ν y := by
  simp only [neF, eval]; omega

theorem eval_allowedF (ν : ℕ → ℕ) (i j m : ℕ) (hmi : m ≠ i) (hmj : m ≠ j) (hi : ν i < n) (hj : ν j < n) :
    eval s pos neg ν (allowedF i j m) ↔ allowed neg ⟨ν i, hi⟩ ⟨ν j, hj⟩ := by
  simp only [allowedF, eval, eval_neF, bd, Function.update_self, Function.update_of_ne hmi.symm,
    Function.update_of_ne hmj.symm]
  unfold allowed
  constructor
  · rintro ⟨hne, hno⟩
    refine ⟨fun e => hne (congrArg Fin.val e), fun z hz => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hz
    constructor
    · rintro ⟨h1, h2⟩
      exact hno ⟨q, hq, Or.inl ⟨⟨hi, hq, h1⟩, ⟨hj, hq, h2⟩⟩⟩
    · rintro ⟨h1, h2⟩
      exact hno ⟨q, hq, Or.inr ⟨⟨hi, hq, h1⟩, ⟨hj, hq, h2⟩⟩⟩
  · rintro ⟨hne, hall⟩
    refine ⟨fun e => hne (Fin.ext e), ?_⟩
    rintro ⟨q, hq, h | h⟩
    · obtain ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ := h
      exact (hall _ (List.getElem_mem hq)).1 ⟨h1, h2⟩
    · obtain ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ := h
      exact (hall _ (List.getElem_mem hq)).2 ⟨h1, h2⟩

end sem

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Gad

section sem2

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

theorem upd_ne (ν : ℕ → ℕ) {x m : ℕ} (v : ℕ) (h : x < m) : Function.update ν m v x = ν x :=
  Function.update_of_ne (by omega) _ _

theorem eval_and (ν : ℕ → ℕ) (φ ψ : Fo) : eval s pos neg ν (.and φ ψ) ↔ eval s pos neg ν φ ∧ eval s pos neg ν ψ :=
  Iff.rfl
theorem eval_or (ν : ℕ → ℕ) (φ ψ : Fo) : eval s pos neg ν (.or φ ψ) ↔ eval s pos neg ν φ ∨ eval s pos neg ν ψ :=
  Iff.rfl
theorem eval_not (ν : ℕ → ℕ) (φ : Fo) : eval s pos neg ν (.not φ) ↔ ¬ eval s pos neg ν φ := Iff.rfl
theorem eval_ex (ν : ℕ → ℕ) (b : Bd) (x : ℕ) (φ : Fo) :
    eval s pos neg ν (.ex b x φ) ↔ ∃ v < bd pos neg b, eval s pos neg (Function.update ν x v) φ := Iff.rfl
theorem eval_lt (ν : ℕ → ℕ) (x y : ℕ) : eval s pos neg ν (.lt x y) ↔ ν x < ν y := Iff.rfl
theorem eval_imp (ν : ℕ → ℕ) (φ ψ : Fo) : eval s pos neg ν (imp φ ψ) ↔ (eval s pos neg ν φ → eval s pos neg ν ψ) := by
  simp only [imp, eval_or, eval_not]; tauto

theorem eval_inP (ν : ℕ → ℕ) (i r : ℕ) (x : Fin n) (R : Fin pos.length) (hx : ν i = x.val) (hR : ν r = R.val) :
    eval s pos neg ν (.inP i r) ↔ x ∈ pos[R] := by
  simp only [eval]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e1 : (⟨ν i, h1⟩ : Fin n) = x := Fin.ext hx
    have e2 : pos[ν r] = pos[R] := by simp [hR]
    rw [e1, e2] at h3; exact h3
  · intro h
    refine ⟨by rw [hx]; exact x.isLt, by rw [hR]; exact R.isLt, ?_⟩
    have e1 : (⟨ν i, by rw [hx]; exact x.isLt⟩ : Fin n) = x := Fin.ext hx
    have e2 : pos[ν r]'(by rw [hR]; exact R.isLt) = pos[R] := by simp [hR]
    rw [e1, e2]; exact h

theorem eval_cardP (ν : ℕ → ℕ) (r k : ℕ) (R : Fin pos.length) (hR : ν r = R.val) :
    eval s pos neg ν (.cardP r k) ↔ pos[R].card = k := by
  simp only [eval]
  constructor
  · rintro ⟨h1, h2⟩
    have e2 : pos[ν r] = pos[R] := by simp [hR]
    rw [← e2]; exact h2
  · intro h
    refine ⟨by rw [hR]; exact R.isLt, ?_⟩
    have e2 : pos[ν r]'(by rw [hR]; exact R.isLt) = pos[R] := by simp [hR]
    rw [e2]; exact h

theorem eval_cardPP (ν : ℕ → ℕ) (r q k : ℕ) (R Q : Fin pos.length) (hR : ν r = R.val) (hQ : ν q = Q.val) :
    eval s pos neg ν (.cardPP r q k) ↔ (pos[R] ∩ pos[Q]).card = k := by
  simp only [eval]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e1 : pos[ν r] = pos[R] := by simp [hR]
    have e2 : pos[ν q] = pos[Q] := by simp [hQ]
    rw [← e1, ← e2]; exact h3
  · intro h
    refine ⟨by rw [hR]; exact R.isLt, by rw [hQ]; exact Q.isLt, ?_⟩
    have e1 : pos[ν r]'(by rw [hR]; exact R.isLt) = pos[R] := by simp [hR]
    have e2 : pos[ν q]'(by rw [hQ]; exact Q.isLt) = pos[Q] := by simp [hQ]
    rw [e1, e2]; exact h

theorem eval_rankP (ν : ℕ → ℕ) (r z k : ℕ) (R : Fin pos.length) (x : Fin n) (hR : ν r = R.val) (hx : ν z = x.val) :
    eval s pos neg ν (.rankP r z k) ↔ rank pos[R] x = k := by
  simp only [eval]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e1 : pos[ν r] = pos[R] := by simp [hR]
    have e2 : (⟨ν z, h2⟩ : Fin n) = x := Fin.ext hx
    rw [← e1, ← e2]; exact h3
  · intro h
    refine ⟨by rw [hR]; exact R.isLt, by rw [hx]; exact x.isLt, ?_⟩
    have e1 : pos[ν r]'(by rw [hR]; exact R.isLt) = pos[R] := by simp [hR]
    have e2 : (⟨ν z, by rw [hx]; exact x.isLt⟩ : Fin n) = x := Fin.ext hx
    rw [e1, e2]; exact h

theorem eval_rankPP (ν : ℕ → ℕ) (r q z k : ℕ) (R Q : Fin pos.length) (x : Fin n) (hR : ν r = R.val)
    (hQ : ν q = Q.val) (hx : ν z = x.val) :
    eval s pos neg ν (.rankPP r q z k) ↔ rank (pos[R] ∩ pos[Q]) x = k := by
  simp only [eval]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have e1 : pos[ν r] = pos[R] := by simp [hR]
    have e2 : pos[ν q] = pos[Q] := by simp [hQ]
    have e3 : (⟨ν z, h3⟩ : Fin n) = x := Fin.ext hx
    rw [← e1, ← e2, ← e3]; exact h4
  · intro h
    refine ⟨by rw [hR]; exact R.isLt, by rw [hQ]; exact Q.isLt, by rw [hx]; exact x.isLt, ?_⟩
    have e1 : pos[ν r]'(by rw [hR]; exact R.isLt) = pos[R] := by simp [hR]
    have e2 : pos[ν q]'(by rw [hQ]; exact Q.isLt) = pos[Q] := by simp [hQ]
    have e3 : (⟨ν z, by rw [hx]; exact x.isLt⟩ : Fin n) = x := Fin.ext hx
    rw [e1, e2, e3]; exact h

theorem eval_eqRow (ν : ℕ → ℕ) (q r : ℕ) (Q R : Fin pos.length) (hQ : ν q = Q.val) (hR : ν r = R.val) :
    eval s pos neg ν (.eqRow q r) ↔ pos[Q] = pos[R] := by
  simp only [eval]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e1 : pos[ν q] = pos[Q] := by simp [hQ]
    have e2 : pos[ν r] = pos[R] := by simp [hR]
    rw [← e1, ← e2]; exact h3
  · intro h
    refine ⟨by rw [hQ]; exact Q.isLt, by rw [hR]; exact R.isLt, ?_⟩
    have e1 : pos[ν q]'(by rw [hQ]; exact Q.isLt) = pos[Q] := by simp [hQ]
    have e2 : pos[ν r]'(by rw [hR]; exact R.isLt) = pos[R] := by simp [hR]
    rw [e1, e2]; exact h

theorem eval_inS (ν : ℕ → ℕ) (i r q : ℕ) (x : Fin n) (R Q : Fin pos.length) (hx : ν i = x.val)
    (hR : ν r = R.val) (hQ : ν q = Q.val) : eval s pos neg ν (inS i r q) ↔ x ∈ pos[R] ∩ pos[Q] := by
  simp only [inS, eval_and, eval_inP s pos neg ν i r x R hx hR, eval_inP s pos neg ν i q x Q hx hQ,
    Finset.mem_inter]

theorem eval_inX (ν : ℕ → ℕ) (i r q : ℕ) (x : Fin n) (R Q : Fin pos.length) (hx : ν i = x.val)
    (hR : ν r = R.val) (hQ : ν q = Q.val) :
    eval s pos neg ν (inX i r q) ↔ x ∈ (pos[R] ∪ pos[Q]) \ (pos[R] ∩ pos[Q]) := by
  simp only [inX, eval_and, eval_or, eval_not, eval_inS s pos neg ν i r q x R Q hx hR hQ,
    eval_inP s pos neg ν i r x R hx hR, eval_inP s pos neg ν i q x Q hx hQ, Finset.mem_sdiff,
    Finset.mem_union]

theorem upd_self (ν : ℕ → ℕ) (m v : ℕ) : Function.update ν m v m = v := Function.update_self _ _ _

theorem eval_forcedWithF (ν : ℕ → ℕ) (a b m : ℕ) (ha : a < m) (hb : b < m) (x y : Fin n)
    (hx : ν a = x.val) (hy : ν b = y.val) :
    eval s pos neg ν (forcedWithF a b m) ↔ forcedWith pos x y := by
  simp only [forcedWithF, eval_and, eval_ex, eval_neF, bd]
  have hne : ν a ≠ ν b ↔ x ≠ y := by
    rw [hx, hy]; exact ⟨fun h e => h (congrArg Fin.val e), fun h e => h (Fin.ext e)⟩
  rw [hne]
  unfold forcedWith
  apply and_congr_right
  intro hxy
  constructor
  · rintro ⟨v, hv, hc, h1, h2⟩
    have u1 := upd_ne ν v ha
    have u2 := upd_ne ν v hb
    rw [eval_cardP s pos neg _ m 2 ⟨v, hv⟩ (by simp)] at hc
    rw [eval_inP s pos neg _ a m x ⟨v, hv⟩ (by rw [u1, hx]) (by simp)] at h1
    rw [eval_inP s pos neg _ b m y ⟨v, hv⟩ (by rw [u2, hy]) (by simp)] at h2
    have e : pos[(⟨v, hv⟩ : Fin pos.length)] = {x, y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      · rw [hc, Finset.card_pair hxy]
    rw [← e]; exact List.getElem_mem _
  · intro hmem
    obtain ⟨v, hv, he⟩ := List.getElem_of_mem hmem
    refine ⟨v, hv, ?_, ?_, ?_⟩
    · rw [eval_cardP s pos neg _ m 2 ⟨v, hv⟩ (by simp)]
      simp only [Fin.getElem_fin]; rw [he, Finset.card_pair hxy]
    · rw [eval_inP s pos neg _ a m x ⟨v, hv⟩ (by rw [upd_ne ν v ha, hx]) (by simp)]
      simp only [Fin.getElem_fin]; rw [he]; simp
    · rw [eval_inP s pos neg _ b m y ⟨v, hv⟩ (by rw [upd_ne ν v hb, hy]) (by simp)]
      simp only [Fin.getElem_fin]; rw [he]; simp

end sem2

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Gad

section sem3

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

theorem upd2_lo (ν : ℕ → ℕ) {x m : ℕ} (v w : ℕ) (h : x < m) :
    Function.update (Function.update ν m v) (m+1) w x = ν x := by
  rw [upd_ne _ w (by omega : x < m + 1), upd_ne ν v h]
theorem upd2_m (ν : ℕ → ℕ) (m v w : ℕ) : Function.update (Function.update ν m v) (m+1) w m = v := by
  rw [upd_ne _ w (by omega : m < m + 1), upd_self]
theorem upd2_m1 (ν : ℕ → ℕ) (m v w : ℕ) : Function.update (Function.update ν m v) (m+1) w (m+1) = w :=
  upd_self _ _ _

theorem eval_forcedF (ν : ℕ → ℕ) (a m : ℕ) (ha : a < m) (x : Fin n) (hx : ν a = x.val) :
    eval s pos neg ν (forcedF a m) ↔ forced pos x := by
  simp only [forcedF, eval_ex, bd]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [eval_forcedWithF s pos neg _ a m (m+1) (by omega) (by omega) x ⟨v, hv⟩
      (by rw [upd_ne ν v ha, hx]) (upd_self ν m v)] at h
    exact ⟨_, h⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.val, y.isLt, (eval_forcedWithF s pos neg _ a m (m+1) (by omega) (by omega) x y
      (by rw [upd_ne ν _ ha, hx]) (upd_self ν m y.val)).mpr hy⟩

theorem eval_hasPosPairF (ν : ℕ → ℕ) (r m : ℕ) (hr : r < m) (R : Fin pos.length) (hR : ν r = R.val) :
    eval s pos neg ν (hasPosPairF r m) ↔ hasPosPair pos pos[R] := by
  simp only [hasPosPairF, eval_ex, eval_and, bd]
  unfold hasPosPair
  constructor
  · rintro ⟨v, hv, w, hw, h1, h2, h3⟩
    rw [eval_forcedWithF s pos neg _ m (m+1) (m+2) (by omega) (by omega) ⟨v, hv⟩ ⟨w, hw⟩
      (upd2_m ν m v w) (upd2_m1 ν m v w)] at h1
    rw [eval_inP s pos neg _ m r ⟨v, hv⟩ R (upd2_m ν m v w) (by rw [upd2_lo ν v w hr, hR])] at h2
    rw [eval_inP s pos neg _ (m+1) r ⟨w, hw⟩ R (upd2_m1 ν m v w) (by rw [upd2_lo ν v w hr, hR])] at h3
    exact ⟨_, _, h1, h2, h3⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨a.val, a.isLt, b.val, b.isLt, ?_, ?_, ?_⟩
    · exact (eval_forcedWithF s pos neg _ m (m+1) (m+2) (by omega) (by omega) a b
        (upd2_m ν m _ _) (upd2_m1 ν m _ _)).mpr h1
    · exact (eval_inP s pos neg _ m r a R (upd2_m ν m _ _) (by rw [upd2_lo ν _ _ hr, hR])).mpr h2
    · exact (eval_inP s pos neg _ (m+1) r b R (upd2_m1 ν m _ _) (by rw [upd2_lo ν _ _ hr, hR])).mpr h3

theorem eval_activeF (ν : ℕ → ℕ) (r m : ℕ) (hr : r < m) (R : Fin pos.length) (hR : ν r = R.val) :
    eval s pos neg ν (activeF r m) ↔ active pos R := by
  simp only [activeF, eval_and, eval_not, eval_ex, eval_lt, bd]
  rw [eval_cardP s pos neg ν r 3 R hR, eval_hasPosPairF s pos neg ν r (m+1) (by omega) R hR]
  unfold active
  apply and_congr_right; intro _
  apply and_congr_left; intro _
  constructor
  · intro h q hq e
    apply h
    refine ⟨q.val, q.isLt, ?_, ?_⟩
    · rw [upd_self, upd_ne ν _ hr, hR]; exact hq
    · exact (eval_eqRow s pos neg _ m r q R (upd_self ν m _) (by rw [upd_ne ν _ hr, hR])).mpr e
  · rintro h ⟨v, hv, hlt, he⟩
    rw [upd_self, upd_ne ν _ hr, hR] at hlt
    rw [eval_eqRow s pos neg _ m r ⟨v, hv⟩ R (upd_self ν m _) (by rw [upd_ne ν _ hr, hR])] at he
    exact h ⟨v, hv⟩ hlt he

theorem eval_partnerF (ν : ℕ → ℕ) (r q m : ℕ) (hr : r < m) (hq : q < m) (R Q : Fin pos.length)
    (hR : ν r = R.val) (hQ : ν q = Q.val) :
    eval s pos neg ν (partnerF r q m) ↔ partner pos R Q := by
  simp only [partnerF, eval_and, eval_neF]
  rw [eval_activeF s pos neg ν r m hr R hR, eval_activeF s pos neg ν q m hq Q hQ,
    eval_cardPP s pos neg ν r q 2 R Q hR hQ, hR, hQ]
  unfold partner
  have : R.val ≠ Q.val ↔ R ≠ Q := ⟨fun h e => h (congrArg Fin.val e), fun h e => h (Fin.ext e)⟩
  rw [this]

theorem eval_holderF (ν : ℕ → ℕ) (r m : ℕ) (hr : r < m) (R : Fin pos.length) (hR : ν r = R.val) :
    eval s pos neg ν (holderF r m) ↔ holder pos R := by
  simp only [holderF, eval_ex, eval_and, eval_lt, bd]
  unfold holder
  constructor
  · rintro ⟨v, hv, hlt, hp⟩
    rw [upd_self, upd_ne ν _ hr, hR] at hlt
    rw [eval_partnerF s pos neg _ r m (m+1) (by omega) (by omega) R ⟨v, hv⟩
      (by rw [upd_ne ν _ hr, hR]) (upd_self ν m v)] at hp
    exact ⟨⟨v, hv⟩, hlt, hp⟩
  · rintro ⟨q, hlt, hp⟩
    refine ⟨q.val, q.isLt, by rw [upd_self, upd_ne ν _ hr, hR]; exact hlt, ?_⟩
    exact (eval_partnerF s pos neg _ r m (m+1) (by omega) (by omega) R q
      (by rw [upd_ne ν _ hr, hR]) (upd_self ν m _)).mpr hp

theorem eval_secondF (ν : ℕ → ℕ) (r m : ℕ) (hr : r < m) (R : Fin pos.length) (hR : ν r = R.val) :
    eval s pos neg ν (secondF r m) ↔ second pos R := by
  simp only [secondF, eval_ex, eval_and, eval_lt, bd]
  unfold second
  constructor
  · rintro ⟨v, hv, hlt, hp⟩
    rw [upd_self, upd_ne ν _ hr, hR] at hlt
    rw [eval_partnerF s pos neg _ r m (m+1) (by omega) (by omega) R ⟨v, hv⟩
      (by rw [upd_ne ν _ hr, hR]) (upd_self ν m v)] at hp
    exact ⟨⟨v, hv⟩, hlt, hp⟩
  · rintro ⟨q, hlt, hp⟩
    refine ⟨q.val, q.isLt, by rw [upd_self, upd_ne ν _ hr, hR]; exact hlt, ?_⟩
    exact (eval_partnerF s pos neg _ r m (m+1) (by omega) (by omega) R q
      (by rw [upd_ne ν _ hr, hR]) (upd_self ν m _)).mpr hp

theorem eval_singleF (ν : ℕ → ℕ) (r m : ℕ) (hr : r < m) (R : Fin pos.length) (hR : ν r = R.val) :
    eval s pos neg ν (singleF r m) ↔ single pos R := by
  simp only [singleF, eval_and, eval_not]
  rw [eval_activeF s pos neg ν r m hr R hR, eval_holderF s pos neg ν r m hr R hR,
    eval_secondF s pos neg ν r m hr R hR]
  rfl

theorem eval_dlockF (ν : ℕ → ℕ) (a m : ℕ) (ha : a < m) (x : Fin n) (hx : ν a = x.val) :
    eval s pos neg ν (dlockF a m) ↔ Dlock pos x := by
  simp only [dlockF, eval_ex, eval_and, eval_lt, bd]
  unfold Dlock
  constructor
  · rintro ⟨v, hv, w, hw, hlt, hp, hS⟩
    rw [upd2_m, upd2_m1] at hlt
    rw [eval_partnerF s pos neg _ m (m+1) (m+2) (by omega) (by omega) ⟨v, hv⟩ ⟨w, hw⟩
      (upd2_m ν m v w) (upd2_m1 ν m v w)] at hp
    rw [eval_inS s pos neg _ a m (m+1) x ⟨v, hv⟩ ⟨w, hw⟩ (by rw [upd2_lo ν v w ha, hx])
      (upd2_m ν m v w) (upd2_m1 ν m v w)] at hS
    exact ⟨⟨v, hv⟩, ⟨w, hw⟩, hlt, hp, hS⟩
  · rintro ⟨r, q, hlt, hp, hS⟩
    refine ⟨r.val, r.isLt, q.val, q.isLt, by rw [upd2_m, upd2_m1]; exact hlt, ?_, ?_⟩
    · exact (eval_partnerF s pos neg _ m (m+1) (m+2) (by omega) (by omega) r q
        (upd2_m ν m _ _) (upd2_m1 ν m _ _)).mpr hp
    · exact (eval_inS s pos neg _ a m (m+1) x r q (by rw [upd2_lo ν _ _ ha, hx])
        (upd2_m ν m _ _) (upd2_m1 ν m _ _)).mpr hS

theorem eval_blockEdgeF (ν : ℕ → ℕ) (i j m : ℕ) (hi : i < m) (hj : j < m) (x y : Fin n)
    (hx : ν i = x.val) (hy : ν j = y.val) :
    eval s pos neg ν (blockEdgeF i j m) ↔ blockEdge pos x y := by
  simp only [blockEdgeF, eval_ex, eval_and, eval_or, eval_lt, bd]
  unfold blockEdge
  constructor
  · rintro ⟨v, hv, w, hw, hlt, hp, hc⟩
    rw [upd2_m, upd2_m1] at hlt
    rw [eval_partnerF s pos neg _ m (m+1) (m+2) (by omega) (by omega) ⟨v, hv⟩ ⟨w, hw⟩
      (upd2_m ν m v w) (upd2_m1 ν m v w)] at hp
    have ex := upd2_lo ν v w hi
    have ey := upd2_lo ν v w hj
    rw [eval_inS s pos neg _ i m (m+1) x ⟨v, hv⟩ ⟨w, hw⟩ (by rw [ex, hx]) (upd2_m ν m v w) (upd2_m1 ν m v w),
      eval_inS s pos neg _ j m (m+1) y ⟨v, hv⟩ ⟨w, hw⟩ (by rw [ey, hy]) (upd2_m ν m v w) (upd2_m1 ν m v w),
      eval_inX s pos neg _ i m (m+1) x ⟨v, hv⟩ ⟨w, hw⟩ (by rw [ex, hx]) (upd2_m ν m v w) (upd2_m1 ν m v w),
      eval_inX s pos neg _ j m (m+1) y ⟨v, hv⟩ ⟨w, hw⟩ (by rw [ey, hy]) (upd2_m ν m v w) (upd2_m1 ν m v w)] at hc
    exact ⟨⟨v, hv⟩, ⟨w, hw⟩, hlt, hp, hc⟩
  · rintro ⟨r, q, hlt, hp, hc⟩
    refine ⟨r.val, r.isLt, q.val, q.isLt, by rw [upd2_m, upd2_m1]; exact hlt, ?_, ?_⟩
    · exact (eval_partnerF s pos neg _ m (m+1) (m+2) (by omega) (by omega) r q
        (upd2_m ν m _ _) (upd2_m1 ν m _ _)).mpr hp
    · have ex := upd2_lo ν r.val q.val hi
      have ey := upd2_lo ν r.val q.val hj
      rw [eval_inS s pos neg _ i m (m+1) x r q (by rw [ex, hx]) (upd2_m ν m _ _) (upd2_m1 ν m _ _),
        eval_inS s pos neg _ j m (m+1) y r q (by rw [ey, hy]) (upd2_m ν m _ _) (upd2_m1 ν m _ _),
        eval_inX s pos neg _ i m (m+1) x r q (by rw [ex, hx]) (upd2_m ν m _ _) (upd2_m1 ν m _ _),
        eval_inX s pos neg _ j m (m+1) y r q (by rw [ey, hy]) (upd2_m ν m _ _) (upd2_m1 ν m _ _)]
      exact hc

theorem eval_insideActiveF (ν : ℕ → ℕ) (i j m : ℕ) (hi : i < m) (hj : j < m) (x y : Fin n)
    (hx : ν i = x.val) (hy : ν j = y.val) :
    eval s pos neg ν (insideActiveF i j m) ↔ insideActive pos x y := by
  simp only [insideActiveF, eval_ex, eval_and, bd]
  unfold insideActive
  constructor
  · rintro ⟨v, hv, ha, h1, h2⟩
    rw [eval_activeF s pos neg _ m (m+1) (by omega) ⟨v, hv⟩ (upd_self ν m v)] at ha
    rw [eval_inP s pos neg _ i m x ⟨v, hv⟩ (by rw [upd_ne ν v hi, hx]) (upd_self ν m v)] at h1
    rw [eval_inP s pos neg _ j m y ⟨v, hv⟩ (by rw [upd_ne ν v hj, hy]) (upd_self ν m v)] at h2
    exact ⟨⟨v, hv⟩, ha, h1, h2⟩
  · rintro ⟨r, ha, h1, h2⟩
    refine ⟨r.val, r.isLt, ?_, ?_, ?_⟩
    · exact (eval_activeF s pos neg _ m (m+1) (by omega) r (upd_self ν m _)).mpr ha
    · exact (eval_inP s pos neg _ i m x r (by rw [upd_ne ν _ hi, hx]) (upd_self ν m _)).mpr h1
    · exact (eval_inP s pos neg _ j m y r (by rw [upd_ne ν _ hj, hy]) (upd_self ν m _)).mpr h2

theorem eval_nameEdgeF (ν : ℕ → ℕ) (i j m : ℕ) (hi : i < m) (hj : j < m) (x y : Fin n)
    (hx : ν i = x.val) (hy : ν j = y.val) :
    eval s pos neg ν (nameEdgeF i j m) ↔ nameEdge pos neg x y := by
  simp only [nameEdgeF, eval_and, eval_imp]
  rw [eval_allowedF s pos neg ν i j m (by omega) (by omega) (by rw [hx]; exact x.isLt) (by rw [hy]; exact y.isLt),
    eval_forcedF s pos neg ν i m hi x hx, eval_forcedF s pos neg ν j m hj y hy,
    eval_forcedWithF s pos neg ν i j m hi hj x y hx hy, eval_forcedWithF s pos neg ν j i m hj hi y x hy hx,
    eval_dlockF s pos neg ν i m hi x hx, eval_dlockF s pos neg ν j m hj y hy,
    eval_blockEdgeF s pos neg ν i j m hi hj x y hx hy, eval_insideActiveF s pos neg ν i j m hi hj x y hx hy]
  unfold nameEdge
  have e1 : (⟨ν i, by rw [hx]; exact x.isLt⟩ : Fin n) = x := Fin.ext hx
  have e2 : (⟨ν j, by rw [hy]; exact y.isLt⟩ : Fin n) = y := Fin.ext hy
  rw [e1, e2]

end sem3

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Gad

section sem4

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

theorem eval_bitF (ν : ℕ → ℕ) (r a b m : ℕ) (hr : r < m) (R : Fin pos.length) (hR : ν r = R.val) :
    eval s pos neg ν (bitF r a b m) ↔ bit pos neg R a b := by
  simp only [bitF, eval_ex, eval_and, bd]
  unfold bit
  constructor
  · rintro ⟨v, hv, w, hw, h1, h2, h3, h4, h5⟩
    have er : Function.update (Function.update ν m v) (m+1) w r = R.val := by rw [upd2_lo ν v w hr, hR]
    rw [eval_inP s pos neg _ m r ⟨v, hv⟩ R (upd2_m ν m v w) er] at h1
    rw [eval_inP s pos neg _ (m+1) r ⟨w, hw⟩ R (upd2_m1 ν m v w) er] at h2
    rw [eval_rankP s pos neg _ r m a R ⟨v, hv⟩ er (upd2_m ν m v w)] at h3
    rw [eval_rankP s pos neg _ r (m+1) b R ⟨w, hw⟩ er (upd2_m1 ν m v w)] at h4
    rw [eval_allowedF s pos neg _ m (m+1) (m+2) (by omega) (by omega)
      (by rw [upd2_m]; exact hv) (by rw [upd2_m1]; exact hw)] at h5
    have e1 : (⟨Function.update (Function.update ν m v) (m+1) w m, by rw [upd2_m]; exact hv⟩ : Fin n) = ⟨v, hv⟩ :=
      Fin.ext (upd2_m ν m v w)
    have e2 : (⟨Function.update (Function.update ν m v) (m+1) w (m+1), by rw [upd2_m1]; exact hw⟩ : Fin n) =
        ⟨w, hw⟩ := Fin.ext (upd2_m1 ν m v w)
    rw [e1, e2] at h5
    exact ⟨_, h1, _, h2, h3, h4, h5⟩
  · rintro ⟨x, hx, y, hy, h3, h4, h5⟩
    have er : Function.update (Function.update ν m x.val) (m+1) y.val r = R.val := by rw [upd2_lo ν _ _ hr, hR]
    refine ⟨x.val, x.isLt, y.val, y.isLt, ?_, ?_, ?_, ?_, ?_⟩
    · exact (eval_inP s pos neg _ m r x R (upd2_m ν m _ _) er).mpr hx
    · exact (eval_inP s pos neg _ (m+1) r y R (upd2_m1 ν m _ _) er).mpr hy
    · exact (eval_rankP s pos neg _ r m a R x er (upd2_m ν m _ _)).mpr h3
    · exact (eval_rankP s pos neg _ r (m+1) b R y er (upd2_m1 ν m _ _)).mpr h4
    · rw [eval_allowedF s pos neg _ m (m+1) (m+2) (by omega) (by omega)
        (by rw [upd2_m]; exact x.isLt) (by rw [upd2_m1]; exact y.isLt)]
      have e1 : (⟨Function.update (Function.update ν m x.val) (m+1) y.val m, by rw [upd2_m]; exact x.isLt⟩ : Fin n) = x :=
        Fin.ext (upd2_m ν m _ _)
      have e2 : (⟨Function.update (Function.update ν m x.val) (m+1) y.val (m+1), by rw [upd2_m1]; exact y.isLt⟩ :
          Fin n) = y := Fin.ext (upd2_m1 ν m _ _)
      rw [e1, e2]; exact h5

theorem eval_litF (ν : ℕ → ℕ) (b : Bool) (φ : Fo) : eval s pos neg ν (litF b φ) ↔ (eval s pos neg ν φ ↔ b = true) := by
  cases b <;> simp [litF, eval_not]

theorem eval_condF (ν : ℕ → ℕ) (b : Bool) (φ : Fo) : eval s pos neg ν (condF b φ) ↔ b = true ∧ eval s pos neg ν φ := by
  cases b <;> simp [condF, eval]

theorem eval_ksF (ν : ℕ → ℕ) (c b01 b02 b12 : Bool) (r z : ℕ) (R : Fin pos.length) (x : Fin n)
    (hR : ν r = R.val) (hx : ν z = x.val) (hlt : rank pos[R] x < 3) :
    eval s pos neg ν (ksF c b01 b02 b12 r z) ↔ tab c b01 b02 b12 (rank pos[R] x) = true := by
  simp only [ksF, eval_or, eval_condF, eval_rankP s pos neg ν r z _ R x hR hx]
  interval_cases h : rank pos[R] x <;> simp

theorem eval_patF (ν : ℕ → ℕ) (r m : ℕ) (hr : r < m) (R : Fin pos.length) (hR : ν r = R.val)
    (b01 b02 b12 : Bool) :
    eval s pos neg ν (patF r m b01 b02 b12) ↔ (bit pos neg R 0 1 ↔ b01 = true) ∧
      (bit pos neg R 0 2 ↔ b02 = true) ∧ (bit pos neg R 1 2 ↔ b12 = true) := by
  simp only [patF, eval_and, eval_litF, eval_bitF s pos neg ν r _ _ m hr R hR]

theorem eval_ff (ν : ℕ → ℕ) : eval s pos neg ν .ff ↔ False := Iff.rfl

theorem tab_iff (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] (T : Bool → Bool → Bool → Prop) :
    (∃ b1 b2 b3 : Bool, (b1 = true ↔ P1) ∧ (b2 = true ↔ P2) ∧ (b3 = true ↔ P3) ∧ T b1 b2 b3) ↔
      T (decide P1) (decide P2) (decide P3) := by
  constructor
  · rintro ⟨b1, b2, b3, h1, h2, h3, hT⟩
    have e1 : b1 = decide P1 := Bool.eq_iff_iff.mpr (by simp [h1])
    have e2 : b2 = decide P2 := Bool.eq_iff_iff.mpr (by simp [h2])
    have e3 : b3 = decide P3 := Bool.eq_iff_iff.mpr (by simp [h3])
    rw [← e1, ← e2, ← e3]; exact hT
  · intro h
    exact ⟨_, _, _, by simp, by simp, by simp, h⟩

open Classical in
theorem eval_tabF (ν : ℕ → ℕ) (c : Bool) (r z m : ℕ) (hr : r < m) (R : Fin pos.length) (x : Fin n)
    (hR : ν r = R.val) (hx : ν z = x.val) (hlt : rank pos[R] x < 3) :
    eval s pos neg ν (tabF c r z m) ↔ ∃ b01 b02 b12 : Bool,
      (b01 = true ↔ bit pos neg R 0 1) ∧ (b02 = true ↔ bit pos neg R 0 2) ∧
      (b12 = true ↔ bit pos neg R 1 2) ∧ tab c b01 b02 b12 (rank pos[R] x) = true := by
  rw [tab_iff _ _ _ (fun b1 b2 b3 => tab c b1 b2 b3 (rank pos[R] x) = true)]
  simp only [tabF, List.foldr, eval_or, eval_and, eval_patF s pos neg ν r m hr R hR,
    eval_ksF s pos neg ν c _ _ _ r z R x hR hx hlt, eval_ff, or_false]
  by_cases h1 : bit pos neg R 0 1 <;> by_cases h2 : bit pos neg R 0 2 <;> by_cases h3 : bit pos neg R 1 2 <;>
    simp [h1, h2, h3]

theorem eval_blkF (ν : ℕ → ℕ) (r q m : ℕ) (hr : r < m) (hq : q < m) (R Q : Fin pos.length)
    (hR : ν r = R.val) (hQ : ν q = Q.val) :
    eval s pos neg ν (blkF r q m) ↔ ∃ x ∈ pos[R] ∩ pos[Q], ∃ y ∈ pos[R] ∩ pos[Q], allowed neg x y := by
  simp only [blkF, eval_ex, eval_and, bd]
  constructor
  · rintro ⟨v, hv, w, hw, h1, h2, h3⟩
    have er : Function.update (Function.update ν m v) (m+1) w r = R.val := by rw [upd2_lo ν v w hr, hR]
    have eq : Function.update (Function.update ν m v) (m+1) w q = Q.val := by rw [upd2_lo ν v w hq, hQ]
    rw [eval_inS s pos neg _ m r q ⟨v, hv⟩ R Q (upd2_m ν m v w) er eq] at h1
    rw [eval_inS s pos neg _ (m+1) r q ⟨w, hw⟩ R Q (upd2_m1 ν m v w) er eq] at h2
    rw [eval_allowedF s pos neg _ m (m+1) (m+2) (by omega) (by omega)
      (by rw [upd2_m]; exact hv) (by rw [upd2_m1]; exact hw)] at h3
    have e1 : (⟨Function.update (Function.update ν m v) (m+1) w m, by rw [upd2_m]; exact hv⟩ : Fin n) = ⟨v, hv⟩ :=
      Fin.ext (upd2_m ν m v w)
    have e2 : (⟨Function.update (Function.update ν m v) (m+1) w (m+1), by rw [upd2_m1]; exact hw⟩ : Fin n) =
        ⟨w, hw⟩ := Fin.ext (upd2_m1 ν m v w)
    rw [e1, e2] at h3
    exact ⟨_, h1, _, h2, h3⟩
  · rintro ⟨x, hx, y, hy, h3⟩
    have er : Function.update (Function.update ν m x.val) (m+1) y.val r = R.val := by rw [upd2_lo ν _ _ hr, hR]
    have eq : Function.update (Function.update ν m x.val) (m+1) y.val q = Q.val := by rw [upd2_lo ν _ _ hq, hQ]
    refine ⟨x.val, x.isLt, y.val, y.isLt, ?_, ?_, ?_⟩
    · exact (eval_inS s pos neg _ m r q x R Q (upd2_m ν m _ _) er eq).mpr hx
    · exact (eval_inS s pos neg _ (m+1) r q y R Q (upd2_m1 ν m _ _) er eq).mpr hy
    · rw [eval_allowedF s pos neg _ m (m+1) (m+2) (by omega) (by omega)
        (by rw [upd2_m]; exact x.isLt) (by rw [upd2_m1]; exact y.isLt)]
      have e1 : (⟨Function.update (Function.update ν m x.val) (m+1) y.val m, by rw [upd2_m]; exact x.isLt⟩ : Fin n) = x :=
        Fin.ext (upd2_m ν m _ _)
      have e2 : (⟨Function.update (Function.update ν m x.val) (m+1) y.val (m+1), by rw [upd2_m1]; exact y.isLt⟩ :
          Fin n) = y := Fin.ext (upd2_m1 ν m _ _)
      rw [e1, e2]; exact h3

theorem eval_holdF (ν : ℕ → ℕ) (r : ℕ) (c : Bool) (z m : ℕ) (hr : r < m) (hz : z < m) (R : Fin pos.length)
    (x : Fin n) (hR : ν r = R.val) (hx : ν z = x.val) :
    eval s pos neg ν (holdF r c z m) ↔ ∃ q, R < q ∧ partner pos R q ∧ x ∈ pos[R] ∩ pos[q] ∧
      rank (pos[R] ∩ pos[q]) x = (if c then 1 else 0) ∧
      ∃ x' ∈ pos[R] ∩ pos[q], ∃ y' ∈ pos[R] ∩ pos[q], allowed neg x' y' := by
  simp only [holdF, eval_ex, eval_and, eval_lt, bd]
  constructor
  · rintro ⟨v, hv, hlt, hp, hS, hrk, hb⟩
    have er : Function.update ν m v r = R.val := by rw [upd_ne ν v hr, hR]
    have ez : Function.update ν m v z = x.val := by rw [upd_ne ν v hz, hx]
    rw [upd_self, er] at hlt
    rw [eval_partnerF s pos neg _ r m (m+1) (by omega) (by omega) R ⟨v, hv⟩ er (upd_self ν m v)] at hp
    rw [eval_inS s pos neg _ z r m x R ⟨v, hv⟩ ez er (upd_self ν m v)] at hS
    rw [eval_rankPP s pos neg _ r m z _ R ⟨v, hv⟩ x er (upd_self ν m v) ez] at hrk
    rw [eval_blkF s pos neg _ r m (m+1) (by omega) (by omega) R ⟨v, hv⟩ er (upd_self ν m v)] at hb
    exact ⟨⟨v, hv⟩, hlt, hp, hS, hrk, hb⟩
  · rintro ⟨q, hlt, hp, hS, hrk, hb⟩
    have er : Function.update ν m q.val r = R.val := by rw [upd_ne ν _ hr, hR]
    have ez : Function.update ν m q.val z = x.val := by rw [upd_ne ν _ hz, hx]
    refine ⟨q.val, q.isLt, by rw [upd_self, er]; exact hlt, ?_, ?_, ?_, ?_⟩
    · exact (eval_partnerF s pos neg _ r m (m+1) (by omega) (by omega) R q er (upd_self ν m _)).mpr hp
    · exact (eval_inS s pos neg _ z r m x R q ez er (upd_self ν m _)).mpr hS
    · exact (eval_rankPP s pos neg _ r m z _ R q x er (upd_self ν m _) ez).mpr hrk
    · exact (eval_blkF s pos neg _ r m (m+1) (by omega) (by omega) R q er (upd_self ν m _)).mpr hb

theorem eval_selAdjF (ν : ℕ → ℕ) (r : ℕ) (c : Bool) (z m : ℕ) (hr : r < m) (hz : z < m)
    (R : Fin pos.length) (x : Fin n) (hR : ν r = R.val) (hx : ν z = x.val) :
    eval s pos neg ν (selAdjF r c z m) ↔ selAdj pos neg R c x := by
  simp only [selAdjF, eval_and, eval_not, eval_or]
  rw [eval_forcedF s pos neg ν z m hz x hx, eval_inP s pos neg ν z r x R hx hR,
    eval_singleF s pos neg ν r m hr R hR, eval_holdF s pos neg ν r c z m hr hz R x hR hx]
  unfold selAdj
  apply and_congr_right; intro _
  apply and_congr_right; intro hxR
  apply or_congr_left
  constructor
  · rintro ⟨hs, ht⟩
    have hlt : rank pos[R] x < 3 := by have := rank_lt_card hxR; rw [hs.1.1] at this; exact this
    exact ⟨hs, (eval_tabF s pos neg ν c r z m hr R x hR hx hlt).mp ht⟩
  · rintro ⟨hs, ht⟩
    have hlt : rank pos[R] x < 3 := by have := rank_lt_card hxR; rw [hs.1.1] at this; exact this
    exact ⟨hs, (eval_tabF s pos neg ν c r z m hr R x hR hx hlt).mpr ht⟩

theorem eval_selPairF (ν : ℕ → ℕ) (r m : ℕ) (hr : r < m) (R : Fin pos.length) (hR : ν r = R.val) :
    eval s pos neg ν (selPairF r m) ↔ selPair pos R := by
  simp only [selPairF, eval_not, eval_singleF s pos neg ν r m hr R hR]; rfl

theorem eval_dumEdgeF (ν : ℕ → ℕ) (z m : ℕ) (hz : z < m) (x : Fin n) (hx : ν z = x.val) :
    eval s pos neg ν (dumEdgeF z m) ↔ dumEdge pos x := by
  simp only [dumEdgeF, eval_and, eval_not, eval_forcedF s pos neg ν z m hz x hx,
    eval_dlockF s pos neg ν z m hz x hx]; rfl

end sem4

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.Fo

open PEqualNP.Outside.L_meta_32581_aux Gad

section sem5

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

theorem eval_ltLin (ν : ℕ → ℕ) (x a b c : ℕ) :
    eval s pos neg ν (.ltLin x a b c) ↔ ν x < a * n + b * pos.length + c := Iff.rfl
theorem eval_eqLin (ν : ℕ → ℕ) (x a b c y : ℕ) :
    eval s pos neg ν (.eqLin x a b c y) ↔ ν x + (a * n + b * pos.length + c) = ν y := Iff.rfl

theorem eval_cellF (ν : ℕ → ℕ) (a b : ℕ) (ha : ν 1 = a) (hb : ν 0 = b) :
    eval s pos neg ν cellF ↔ adjN pos neg a b := by
  have up0 : ∀ v, Function.update ν 2 v 0 = b := fun v => by rw [upd_ne ν v (by omega : 0 < 2), hb]
  have up1 : ∀ v, Function.update ν 2 v 1 = a := fun v => by rw [upd_ne ν v (by omega : 1 < 2), ha]
  simp only [cellF, eval_or, eval_and, eval_not, eval_ltLin, eval_ex, eval_eqLin, bd, ha, hb,
    one_mul, zero_mul, add_zero, zero_add, upd_self, up0, up1]
  unfold adjN
  by_cases h1 : b < n
  · have h2 : b < n + pos.length := by omega
    have h3 : b < n + 2 * pos.length := by omega
    rw [dif_pos h1]
    simp only [h1, h2, h3, not_true_eq_false, false_and, or_false, true_and]
    constructor
    · rintro ⟨hal, he⟩
      exact ⟨hal, (eval_nameEdgeF s pos neg ν 1 0 2 (by omega) (by omega) ⟨a, hal⟩ ⟨b, h1⟩ ha hb).mp he⟩
    · rintro ⟨hal, he⟩
      exact ⟨hal, (eval_nameEdgeF s pos neg ν 1 0 2 (by omega) (by omega) ⟨a, hal⟩ ⟨b, h1⟩ ha hb).mpr he⟩
  · rw [dif_neg h1]
    by_cases h2 : b < n + pos.length
    · have h3 : b < n + 2 * pos.length := by omega
      rw [dif_pos h2]
      simp only [h1, h2, h3, false_and, false_or, not_false_eq_true, true_and, not_true_eq_false, or_false]
      constructor
      · rintro ⟨hal, v, hv, he, hs⟩
        exact ⟨hal, (eval_selAdjF s pos neg _ 2 false 1 3 (by omega) (by omega) ⟨b - n, by omega⟩ ⟨a, hal⟩
          (by rw [upd_self]; simp only [Fin.val_mk]; omega) (up1 v)).mp hs⟩
      · rintro ⟨hal, hs⟩
        refine ⟨hal, b - n, by omega, by omega, ?_⟩
        exact (eval_selAdjF s pos neg _ 2 false 1 3 (by omega) (by omega) ⟨b - n, by omega⟩ ⟨a, hal⟩
          (by rw [upd_self]) (up1 _)).mpr hs
    · rw [dif_neg h2]
      by_cases h3 : b < n + 2 * pos.length
      · rw [dif_pos h3]
        simp only [h1, h2, h3, false_and, false_or, not_false_eq_true, true_and, not_true_eq_false, or_false]
        apply or_congr
        · constructor
          · rintro ⟨hal, v, hv, he, hs⟩
            exact ⟨hal, (eval_selAdjF s pos neg _ 2 true 1 3 (by omega) (by omega) ⟨b - n - pos.length, by omega⟩
              ⟨a, hal⟩ (by rw [upd_self]; simp only [Fin.val_mk]; omega) (up1 v)).mp hs⟩
          · rintro ⟨hal, hs⟩
            refine ⟨hal, b - n - pos.length, by omega, by omega, ?_⟩
            exact (eval_selAdjF s pos neg _ 2 true 1 3 (by omega) (by omega) ⟨b - n - pos.length, by omega⟩
              ⟨a, hal⟩ (by rw [upd_self]) (up1 _)).mpr hs
        · constructor
          · rintro ⟨v, hv, he, he2, hs⟩
            refine ⟨by omega, ?_⟩
            exact (eval_selPairF s pos neg _ 2 3 (by omega) ⟨b - n - pos.length, by omega⟩
              (by rw [upd_self]; simp only [Fin.val_mk]; omega)).mp hs
          · rintro ⟨he2, hs⟩
            refine ⟨b - n - pos.length, by omega, by omega, by omega, ?_⟩
            exact (eval_selPairF s pos neg _ 2 3 (by omega) ⟨b - n - pos.length, by omega⟩
              (by rw [upd_self])).mpr hs
      · rw [dif_neg h3]
        simp only [h1, h2, h3, false_and, false_or, not_false_eq_true, true_and]
        constructor
        · rintro ⟨hal, hd⟩
          exact ⟨hal, (eval_dumEdgeF s pos neg ν 1 2 (by omega) ⟨a, hal⟩ ha).mp hd⟩
        · rintro ⟨hal, hd⟩
          exact ⟨hal, (eval_dumEdgeF s pos neg ν 1 2 (by omega) ⟨a, hal⟩ ha).mpr hd⟩

theorem eval_feasF (ν : ℕ → ℕ) : eval s pos neg ν feasF ↔ feasible pos neg s := by
  simp only [feasF, eval_and, eval_not, eval_ex, eval_or, bd]
  unfold feasible
  refine and_congr ?_ (and_congr ?_ (and_congr Iff.rfl ?_))
  · constructor
    · intro h R hR
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hR
      by_contra hc
      apply h
      refine ⟨v, hv, ?_⟩
      rw [eval_cardP s pos neg _ 0 0 ⟨v, hv⟩ (upd_self ν 0 v), eval_cardP s pos neg _ 0 1 ⟨v, hv⟩ (upd_self ν 0 v)]
      simp only [Fin.getElem_fin]; omega
    · rintro h ⟨v, hv, hc⟩
      rw [eval_cardP s pos neg _ 0 0 ⟨v, hv⟩ (upd_self ν 0 v), eval_cardP s pos neg _ 0 1 ⟨v, hv⟩ (upd_self ν 0 v)] at hc
      have := h _ (List.getElem_mem hv)
      simp only [Fin.getElem_fin] at hc; omega
  · constructor
    · intro h z hz
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hz
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      apply h
      refine ⟨v, hv, w.val, w.isLt, ?_⟩
      simp only [eval]
      simp only [Function.update_apply]
      simp only [show (1 : ℕ) ≠ 0 by omega, if_true, if_false]
      exact ⟨⟨w.isLt, hv, hw1⟩, ⟨w.isLt, hv, hw2⟩⟩
    · rintro h ⟨v, hv, w, hw, hc⟩
      simp only [eval, Function.update_apply, show (1 : ℕ) ≠ 0 by omega, if_true, if_false] at hc
      obtain ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ := hc
      exact Finset.disjoint_left.mp (h _ (List.getElem_mem hv)) h1 h2
  · have u0 : ∀ a b c, Function.update (Function.update (Function.update ν 0 a) 1 b) 2 c 0 = a := by
      intro a b c; simp [Function.update_apply]
    have u1 : ∀ a b c, Function.update (Function.update (Function.update ν 0 a) 1 b) 2 c 1 = b := by
      intro a b c; simp [Function.update_apply]
    have u2 : ∀ a b c, Function.update (Function.update (Function.update ν 0 a) 1 b) 2 c 2 = c := by
      intro a b c; simp [Function.update_apply]
    constructor
    · intro h a b c hab hac
      by_contra hbc
      apply h
      refine ⟨a.val, a.isLt, b.val, b.isLt, c.val, c.isLt, ?_, ?_, ?_⟩
      · exact (eval_forcedWithF s pos neg _ 0 1 3 (by omega) (by omega) a b (u0 _ _ _) (u1 _ _ _)).mpr hab
      · exact (eval_forcedWithF s pos neg _ 0 2 3 (by omega) (by omega) a c (u0 _ _ _) (u2 _ _ _)).mpr hac
      · rw [eval_neF, u1, u2]; exact fun e => hbc (Fin.ext e)
    · rintro h ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩
      rw [eval_forcedWithF s pos neg _ 0 1 3 (by omega) (by omega) ⟨a, ha⟩ ⟨b, hb⟩ (u0 _ _ _) (u1 _ _ _)] at h1
      rw [eval_forcedWithF s pos neg _ 0 2 3 (by omega) (by omega) ⟨a, ha⟩ ⟨c, hc⟩ (u0 _ _ _) (u2 _ _ _)] at h2
      rw [eval_neF, u1, u2] at h3
      exact h3 (congrArg Fin.val (h _ _ _ h1 h2))

end sem5

end PEqualNP.Outside.L_meta_32581_aux.Fo

namespace PEqualNP.Outside.L_meta_32581_aux.WriteP

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal Lib.Machines Comb Fo Gad

def KE : Expr :=
  ((readN Expr.arg).append ((readP Expr.arg).append (readP Expr.arg))).append
    (((readS Expr.arg).append (readS Expr.arg)).drop (readN Expr.arg))

def cellsE : Expr :=
  .map KE KE (.map (.lit [true]) KE.outer
    (.select ((Expr.arg.outer).lt Expr.arg) (.lit []) (.select (compile [0, 1] cellF) (.lit [false]) (.lit [true]))))

def writeE : Expr :=
  .select (compile [] feasF) (.lit [true, false]) ((KE.append (.lit [false])).append cellsE)

def write (w : Bits) : Bits := writeE.run (pairB [] w)

theorem write_fast :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x) write, ∀ i, Finite (M.tm.Γ i) :=
  cpt_to_fast (f := write) (show CPTs (fun x => writeE.run (pairB [] x)) from
    cpt_comp (cpt_pairB2 (cpt_const []) cpt_id) writeE.fast)

section spec

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

def kOf : ℕ := n + 2 * pos.length + (n - 2 * s)

theorem KE_run : KE.run (envOf (packedInput s pos neg []) []) = un (kOf s pos) := by
  have hIN : Expr.arg.run (envOf (packedInput s pos neg []) []) = packedInput s pos neg [] := by
    simp [envOf, Expr.run, unpairB_pairB]
  obtain ⟨hs, hn, hp, -, -, -, -⟩ := parsedFields s pos neg [] _ _ hIN
  simp only [KE, Expr.run] at hs hn hp ⊢
  rw [hn, hp, hs, q40]
  simp only [un, List.length_append, List.length_replicate, List.drop_replicate, List.replicate_append_replicate,
    kOf]
  congr 1; omega

open Classical in
theorem cell_run (a b : ℕ) :
    (Expr.select ((Expr.arg.outer).lt Expr.arg) (.lit [])
      (.select (compile [0, 1] cellF) (.lit [false]) (.lit [true]))).run
      (pairB (pairB (envOf (packedInput s pos neg []) []) (un a)) (un b)) =
      if a < b then [decide (adjN pos neg a b)] else [] := by
  classical
  rw [run_select, truth_lt, outer_run, arg_run, arg_run, un_length, un_length]
  by_cases hab : a < b
  · rw [if_pos hab, if_pos hab, run_select]
    have e : pairB (pairB (envOf (packedInput s pos neg []) []) (un a)) (un b) =
        envOf (packedInput s pos neg []) ([0, 1].map (fun i => if i = 0 then b else a)) := rfl
    rw [e, compile_ok s pos neg [] _ rfl cellF [0, 1] _ cellF_wf,
      eval_cellF s pos neg _ a b (by simp) (by simp)]
    by_cases h : adjN pos neg a b
    · simp [h, Expr.run]
    · simp [h, Expr.run]
  · rw [if_neg hab, if_neg hab]; rfl

open Classical in
theorem cell_len (a b : ℕ) :
    ((Expr.select ((Expr.arg.outer).lt Expr.arg) (.lit [])
      (.select (compile [0, 1] cellF) (.lit [false]) (.lit [true]))).run
      (pairB (pairB (envOf (packedInput s pos neg []) []) (un a)) (un b))).length ≤ 1 := by
  classical
  rw [cell_run]; split_ifs <;> simp

open Classical in
theorem cellsE_run : cellsE.run (envOf (packedInput s pos neg []) []) =
    (pairsL (kOf s pos)).map (fun z => decide (adjN pos neg z.1.val z.2.val)) := by
  have hk := KE_run s pos neg
  rw [cellsE, map2_run _ _ KE _ _ (kOf s pos) hk (fun a b _ _ => cell_len s pos neg a b) (fun a _ => ?_)]
  · simp only [cell_run, flatMap_range_fin]
    rw [List.map_eq_flatMap, ← pairs_flatMap (kOf s pos) (fun z => [decide (adjN pos neg z.1.val z.2.val)])]
    rfl
  · rw [hk, un_length]
    calc ((List.range (kOf s pos)).flatMap _).length ≤ (List.range (kOf s pos)).length * 1 :=
          length_flatMap_le _ _ 1 (fun b _ => cell_len s pos neg a b)
      _ = kOf s pos := by simp

open Classical in
theorem write_spec :
    write (packedInput s pos neg []) = if feasible pos neg s then
      rawHeader (kOf s pos) ++ (pairsL (kOf s pos)).map (fun z => decide (adjN pos neg z.1.val z.2.val))
    else [true, false] := by
  have e : write (packedInput s pos neg []) =
      writeE.run (envOf (packedInput s pos neg []) (([] : List ℕ).map (fun _ => (0 : ℕ)))) := rfl
  rw [e, writeE, run_select, compile_ok s pos neg [] _ rfl feasF [] (fun _ => (0 : ℕ)) feasF_wf, eval_feasF]
  by_cases hf : feasible pos neg s
  · rw [if_pos hf, if_pos hf]
    simp only [List.map_nil, Expr.run]
    rw [KE_run, cellsE_run, rawHeader]
  · rw [if_neg hf, if_neg hf]; rfl

end spec

end PEqualNP.Outside.L_meta_32581_aux.WriteP

namespace PEqualNP.Outside.L_meta_32581_aux.DecodeP

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal Lib.Machines Comb Fo Gad WriteP

theorem blank_getD (l : List Bool) (i : ℕ) : (blank l).getD i false = false := by
  unfold blank
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem natW_getD (w z h : ℕ) (hh : h < w) : (natW (un w) (un z)).getD h false = z.testBit h := by
  unfold natW padW
  rw [q12, un_length, q71, un_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hh, ← List.getD_eq_getElem?_getD]
  rw [q78]
  by_cases hb : h < z.bits.length
  · exact List.getD_append _ _ _ _ hb
  · rw [List.getD_append_right _ _ _ _ (by omega), blank_getD, List.getD_eq_default _ _ (by omega)]

theorem flatMap_true (m : ℕ) : (List.range m).flatMap (fun _ => [true]) = un m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp [un, List.replicate_succ']

def WW : Expr := .map (.lit [true]) (.nbits KE) (.lit [true])
def FF : Expr := afterRows Expr.arg

def eqFieldE (d : ℕ) (iE JE : Expr) : Expr :=
  ((outerN d WW).any (xorE ((((iE.outer).mul (outerN (d+1) WW)).append .arg).get (outerN (d+1) FF))
    (Expr.arg.get (.bin (outerN (d+1) WW) JE.outer)))).bnot

def condE : Expr :=
  let I3 := Expr.arg.outer.outer
  let J3 := Expr.arg.outer
  let N3 := outerN 3 (readN Expr.arg)
  let P3 := outerN 3 (readP Expr.arg)
  (eqFieldE 2 Expr.arg.outer Expr.arg).bor ((outerN 2 (readP Expr.arg)).any
    (((eqFieldE 3 I3 (N3.append .arg)).band (eqFieldE 3 J3 ((N3.append P3).append .arg))).bor
      ((eqFieldE 3 I3 ((N3.append P3).append .arg)).band (eqFieldE 3 J3 (N3.append .arg)))))

def decodeE : Expr :=
  .map (readN Expr.arg) (readN Expr.arg) (.map (.lit [true]) (readN Expr.arg).outer
    (.select ((Expr.arg.outer).lt Expr.arg) (.lit []) (.select condE (.lit [false]) (.lit [true]))))

def decode (w : Bits) : Bits := decodeE.run (pairB [] w)

theorem decode_fast :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x) decode, ∀ i, Finite (M.tm.Γ i) :=
  cpt_to_fast (f := decode) (show CPTs (fun x => decodeE.run (pairB [] x)) from
    cpt_comp (cpt_pairB2 (cpt_const []) cpt_id) decodeE.fast)

def copiesE : Expr :=
  .nbits (.select (compile [] feasF) (.lit []) (((readS Expr.arg).append (readS Expr.arg)).drop (readN Expr.arg)))

def copies (w : Bits) : Bits := copiesE.run (pairB [] w)

theorem copies_fast :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x) copies, ∀ i, Finite (M.tm.Γ i) :=
  cpt_to_fast (f := copies) (show CPTs (fun x => copiesE.run (pairB [] x)) from
    cpt_comp (cpt_pairB2 (cpt_const []) cpt_id) copiesE.fast)

theorem truth_xor (a b : Expr) (env : Bits) :
    truth (xorE a b) env ↔ ¬ (truth a env ↔ truth b env) := by
  unfold xorE
  rw [truth_or, truth_and, truth_and, truth_not, truth_not]
  tauto

theorem outerN_len (IN : Bits) (e : Expr) (vs : List ℕ) :
    (outerN vs.length e).run (envOf IN vs) = e.run (envOf IN []) := by
  rw [outerN_run IN e vs.length vs le_rfl, List.drop_length]

def fieldEq (F : Bits) (W i J : ℕ) : Prop := ∀ h < W, F.getD (i * W + h) false = J.testBit h

theorem eqField_truth (d : ℕ) (iE JE : Expr) (env : Bits) (W i J : ℕ) (F : Bits)
    (hW : (outerN d WW).run env = un W) (hF : (outerN d FF).run env = F)
    (hi : iE.run env = un i) (hJ : JE.run env = un J) :
    truth (eqFieldE d iE JE) env ↔ fieldEq F W i J := by
  unfold eqFieldE
  rw [truth_not, truth_any, hW, un_length]
  have key : ∀ h, h < W → (truth (xorE ((((iE.outer).mul (outerN (d+1) WW)).append .arg).get (outerN (d+1) FF))
      (Expr.arg.get (.bin (outerN (d+1) WW) JE.outer))) (pairB env (un h)) ↔
      F.getD (i * W + h) false ≠ J.testBit h) := by
    intro h hh
    rw [truth_xor, truth_get, truth_get]
    have e1 : (outerN (d+1) FF).run (pairB env (un h)) = F := by
      show (outerN d FF).outer.run (pairB env (un h)) = F
      rw [outer_run, hF]
    have e2 : (outerN (d+1) WW).run (pairB env (un h)) = un W := by
      show (outerN d WW).outer.run (pairB env (un h)) = un W
      rw [outer_run, hW]
    have e3 : ((((iE.outer).mul (outerN (d+1) WW)).append .arg).run (pairB env (un h))).length = i * W + h := by
      show (mulU (iE.outer.run (pairB env (un h))) ((outerN (d+1) WW).run (pairB env (un h))) ++
        Expr.arg.run (pairB env (un h))).length = i * W + h
      rw [outer_run, e2, arg_run, hi]
      simp only [List.length_append, mulU, un_length]
    have e4 : (Expr.bin (outerN (d+1) WW) JE.outer).run (pairB env (un h)) = natW (un W) (un J) := by
      show natW ((outerN (d+1) WW).run (pairB env (un h))) (JE.outer.run (pairB env (un h))) = _
      rw [e2, outer_run, hJ]
    rw [e1, e3, e4, arg_run, un_length, natW_getD W J h hh]
    generalize F.getD (i * W + h) false = a
    generalize J.testBit h = b
    cases a <;> cases b <;> simp
  constructor
  · intro hn h hh
    by_contra hne
    exact hn ⟨h, hh, (key h hh).mpr hne⟩
  · rintro hall ⟨h, hh, ht⟩
    exact (key h hh).mp ht (hall h hh)

section spec

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

theorem arg_env (F : Bits) : Expr.arg.run (envOf (packedInput s pos neg F) []) = packedInput s pos neg F := by
  simp [envOf, Expr.run, unpairB_pairB]

theorem KE_run_t (F : Bits) : KE.run (envOf (packedInput s pos neg F) []) = un (kOf s pos) := by
  obtain ⟨hs, hn, hp, -, -, -, -⟩ := parsedFields s pos neg F _ _ (arg_env s pos neg F)
  simp only [KE, Expr.run] at hs hn hp ⊢
  rw [hn, hp, hs, q40]
  simp only [un, List.length_append, List.length_replicate, List.drop_replicate, List.replicate_append_replicate,
    kOf]
  congr 1; omega

theorem WW_run (F : Bits) : WW.run (envOf (packedInput s pos neg F) []) = un (kOf s pos).bits.length := by
  rw [WW, map_run]
  show (List.range (q48 (KE.run (envOf (packedInput s pos neg F) []))).length).flatMap
    (fun _ => takeN [true] [true]) = _
  rw [KE_run_t s pos neg F, q71, un_length]
  exact flatMap_true _

theorem FF_run (F : Bits) : FF.run (envOf (packedInput s pos neg F) []) = F :=
  (parsedFields s pos neg F _ _ (arg_env s pos neg F)).2.2.2.2.2.2

def condF (n L : ℕ) (F : Bits) (W i j : ℕ) : Prop :=
  fieldEq F W i j ∨ ∃ r < L, (fieldEq F W i (n + r) ∧ fieldEq F W j (n + L + r)) ∨
    (fieldEq F W i (n + L + r) ∧ fieldEq F W j (n + r))

theorem condE_truth (F : Bits) (i j : ℕ) :
    truth condE (pairB (pairB (envOf (packedInput s pos neg F) []) (un i)) (un j)) ↔
      condF n pos.length F (kOf s pos).bits.length i j := by
  obtain ⟨-, hn, hp, -, -, -, -⟩ := parsedFields s pos neg F _ _ (arg_env s pos neg F)
  have hW0 := WW_run s pos neg F
  have hF0 := FF_run s pos neg F
  generalize packedInput s pos neg F = IN at hn hp hW0 hF0 ⊢
  generalize (kOf s pos).bits.length = W at hW0 ⊢
  generalize pos.length = L at hp ⊢
  have e2W : (outerN 2 WW).run (pairB (pairB (envOf IN []) (un i)) (un j)) = un W :=
    (outerN_len IN WW [j, i]).trans hW0
  have e2F : (outerN 2 FF).run (pairB (pairB (envOf IN []) (un i)) (un j)) = F :=
    (outerN_len IN FF [j, i]).trans hF0
  have e2P : (outerN 2 (readP Expr.arg)).run (pairB (pairB (envOf IN []) (un i)) (un j)) = un L :=
    (outerN_len IN _ [j, i]).trans hp
  have h0 := eqField_truth 2 Expr.arg.outer Expr.arg _ W i j F e2W e2F
    (by rw [outer_run, arg_run]) (by rw [arg_run])
  dsimp only [condE]
  rw [truth_or, truth_any, h0, e2P, un_length]
  unfold condF
  apply or_congr Iff.rfl
  apply exists_congr; intro r; apply and_congr_right; intro _
  have e3W : (outerN 3 WW).run (pairB (pairB (pairB (envOf IN []) (un i)) (un j)) (un r)) = un W :=
    (outerN_len IN WW [r, j, i]).trans hW0
  have e3F : (outerN 3 FF).run (pairB (pairB (pairB (envOf IN []) (un i)) (un j)) (un r)) = F :=
    (outerN_len IN FF [r, j, i]).trans hF0
  have e3N : (outerN 3 (readN Expr.arg)).run (pairB (pairB (pairB (envOf IN []) (un i)) (un j)) (un r)) = un n :=
    (outerN_len IN _ [r, j, i]).trans hn
  have e3P : (outerN 3 (readP Expr.arg)).run (pairB (pairB (pairB (envOf IN []) (un i)) (un j)) (un r)) = un L :=
    (outerN_len IN _ [r, j, i]).trans hp
  have eI : (Expr.arg.outer.outer).run (pairB (pairB (pairB (envOf IN []) (un i)) (un j)) (un r)) = un i := by
    rw [outer_run, outer_run, arg_run]
  have eJ : (Expr.arg.outer).run (pairB (pairB (pairB (envOf IN []) (un i)) (un j)) (un r)) = un j := by
    rw [outer_run, arg_run]
  have eU : ((outerN 3 (readN Expr.arg)).append Expr.arg).run
      (pairB (pairB (pairB (envOf IN []) (un i)) (un j)) (un r)) = un (n + r) := by
    show (outerN 3 (readN Expr.arg)).run _ ++ Expr.arg.run _ = _
    rw [e3N, arg_run]; simp only [un, List.replicate_append_replicate]
  have eV : (((outerN 3 (readN Expr.arg)).append (outerN 3 (readP Expr.arg))).append Expr.arg).run
      (pairB (pairB (pairB (envOf IN []) (un i)) (un j)) (un r)) = un (n + L + r) := by
    show ((outerN 3 (readN Expr.arg)).run _ ++ (outerN 3 (readP Expr.arg)).run _) ++ Expr.arg.run _ = _
    rw [e3N, e3P, arg_run]; simp only [un, List.replicate_append_replicate]
  rw [truth_or, truth_and, truth_and,
    eqField_truth 3 _ _ _ W i (n + r) F e3W e3F eI eU,
    eqField_truth 3 _ _ _ W j (n + L + r) F e3W e3F eJ eV,
    eqField_truth 3 _ _ _ W i (n + L + r) F e3W e3F eI eV,
    eqField_truth 3 _ _ _ W j (n + r) F e3W e3F eJ eU]

open Classical in
theorem decode_cell (F : Bits) (a b : ℕ) :
    (Expr.select ((Expr.arg.outer).lt Expr.arg) (.lit [])
      (.select condE (.lit [false]) (.lit [true]))).run
      (pairB (pairB (envOf (packedInput s pos neg F) []) (un a)) (un b)) =
      if a < b then [decide (condF n pos.length F (kOf s pos).bits.length a b)] else [] := by
  rw [run_select, truth_lt, outer_run, arg_run, arg_run, un_length, un_length]
  by_cases hab : a < b
  · rw [if_pos hab, if_pos hab, run_select, condE_truth]
    by_cases h : condF n pos.length F (kOf s pos).bits.length a b
    · simp [h, Expr.run]
    · simp [h, Expr.run]
  · rw [if_neg hab, if_neg hab]; rfl

open Classical in
theorem decode_cell_len (F : Bits) (a b : ℕ) :
    ((Expr.select ((Expr.arg.outer).lt Expr.arg) (.lit [])
      (.select condE (.lit [false]) (.lit [true]))).run
      (pairB (pairB (envOf (packedInput s pos neg F) []) (un a)) (un b))).length ≤ 1 := by
  rw [decode_cell]; split_ifs <;> simp

open Classical in
theorem decode_spec (F : Bits) :
    decode (packedInput s pos neg F) =
      (pairsL n).map (fun z => decide (condF n pos.length F (kOf s pos).bits.length z.1.val z.2.val)) := by
  obtain ⟨-, hn, -, -, -, -, -⟩ := parsedFields s pos neg F _ _ (arg_env s pos neg F)
  show decodeE.run (envOf (packedInput s pos neg F) []) = _
  rw [decodeE, map2_run _ _ (readN Expr.arg) _ _ n hn (fun a b _ _ => decode_cell_len s pos neg F a b)
    (fun a _ => ?_)]
  · simp only [decode_cell, flatMap_range_fin]
    rw [List.map_eq_flatMap,
      ← pairs_flatMap n (fun z => [decide (condF n pos.length F (kOf s pos).bits.length z.1.val z.2.val)])]
    rfl
  · rw [hn, un_length]
    calc ((List.range n).flatMap _).length ≤ (List.range n).length * 1 :=
          length_flatMap_le _ _ 1 (fun b _ => decode_cell_len s pos neg F a b)
      _ = n := by simp

open Classical in
theorem copies_spec :
    copies (packedInput s pos neg []) = (if feasible pos neg s then n - 2 * s else 0).bits := by
  have e : copies (packedInput s pos neg []) =
      q48 ((Expr.select (compile [] feasF) (.lit [])
        (((readS Expr.arg).append (readS Expr.arg)).drop (readN Expr.arg))).run
        (envOf (packedInput s pos neg []) (([] : List ℕ).map (fun _ => (0 : ℕ))))) := rfl
  rw [e, run_select, compile_ok s pos neg [] _ rfl feasF [] (fun _ => (0 : ℕ)) feasF_wf, eval_feasF, q71]
  by_cases hf : feasible pos neg s
  · rw [if_pos hf, if_pos hf]
    obtain ⟨hs, hn, -, -, -, -, -⟩ := parsedFields s pos neg [] _ _ (arg_env s pos neg [])
    simp only [List.map_nil]
    show (dropN' ((readS Expr.arg).run _ ++ (readS Expr.arg).run _) ((readN Expr.arg).run _)).length.bits = _
    rw [hs, hn, q40]
    simp [un, two_mul]
  · rw [if_neg hf, if_neg hf]; rfl

end spec

end PEqualNP.Outside.L_meta_32581_aux.DecodeP

namespace PEqualNP.Outside.L_meta_32581_aux.GlueA

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal Lib.Machines Comb Fo Gad WriteP DecodeP Core

theorem fields_getD (k W : ℕ) (g : Fin k → ℕ) (i h : ℕ) (hi : i < k) (hh : h < W) :
    ((List.finRange k).flatMap (fun a => (List.range W).map (fun b => (g a).testBit b))).getD (i * W + h) false =
      (g ⟨i, hi⟩).testBit h := by
  have hl : i < (List.finRange k).length := by simpa using hi
  have key := getD_flatMap (List.finRange k) (fun a => (List.range W).map (fun b => (g a).testBit b)) false i hl h
    (by simpa using hh)
  have hs : (((List.finRange k).take i).map
      (fun a => ((List.range W).map (fun b => (g a).testBit b)).length)).sum = i * W := by
    simp only [List.length_map, List.length_range]
    rw [List.map_const', List.sum_replicate, List.length_take, List.length_finRange, smul_eq_mul,
      min_eq_left hi.le]
  rw [hs] at key
  rw [key]
  simp [hh]

theorem eq_of_bits (W x y : ℕ) (hx : x < 2 ^ W) (hy : y < 2 ^ W) (h : ∀ b < W, x.testBit b = y.testBit b) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < W
  · exact h b hb
  · have hW : 2 ^ W ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hW), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hW)]

theorem fieldEq_iff (k : ℕ) (g : Fin k → ℕ) (hg : ∀ a, g a < k) (i J : ℕ) (hi : i < k) (hJ : J < k) :
    fieldEq ((List.finRange k).flatMap (fun a => (List.range (k.log2 + 1)).map (fun b => (g a).testBit b)))
      (k.log2 + 1) i J ↔ g ⟨i, hi⟩ = J := by
  have hk : k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
  constructor
  · intro h
    refine eq_of_bits (k.log2 + 1) _ _ (lt_trans (hg _) hk) (lt_trans hJ hk) (fun b hb => ?_)
    rw [← h b hb, fields_getD k _ g i b hi hb]
  · rintro e b hb
    rw [fields_getD k _ g i b hi hb, e]

section cond

variable {n : ℕ} {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))} {t : ℕ}

theorem cond_iff {P : ℕ → ℕ} (hP : PM pos neg t P) (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i < j) :
    (P i = j ∨ ∃ r < pos.length, (P i = n + r ∧ P j = n + pos.length + r) ∨
      (P i = n + pos.length + r ∧ P j = n + r)) ↔ nameOf n pos.length P i = j := by
  have hik : i < n + 2 * pos.length + t := by omega
  have hjk : j < n + 2 * pos.length + t := by omega
  constructor
  · rintro (h | ⟨r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · simp [nameOf, h, hj]
    · have e : nameOf n pos.length P i = P (P i + pos.length) := by
        simp [nameOf, h1, show ¬ n + r < n by omega, show n + r < n + pos.length by omega]
      rw [e, h1, show n + r + pos.length = n + pos.length + r by omega, ← h2, hP.inv j hjk]
    · have e : nameOf n pos.length P i = P (P i - pos.length) := by
        simp [nameOf, h1, show ¬ n + pos.length + r < n by omega,
          show ¬ n + pos.length + r < n + pos.length by omega,
          show n + pos.length + r < n + 2 * pos.length by omega]
      rw [e, h1, show n + pos.length + r - pos.length = n + r by omega, ← h2, hP.inv j hjk]
  · intro h
    have hlt := hP.lt i hik
    unfold nameOf at h
    split_ifs at h with h1 h2 h3
    · exact Or.inl h
    · right
      refine ⟨P i - n, by omega, Or.inl ⟨by omega, ?_⟩⟩
      rw [← h, hP.inv _ (by omega)]; omega
    · right
      refine ⟨P i - n - pos.length, by omega, Or.inr ⟨by omega, ?_⟩⟩
      rw [← h, hP.inv _ (by omega)]; omega
    · omega

theorem condF_iff {P : Equiv.Perm (Fin (n + 2 * pos.length + t))} (hP : PM pos neg t (extF P))
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i < j) :
    DecodeP.condF n pos.length
      ((List.finRange (n + 2 * pos.length + t)).flatMap (fun a =>
        (List.range ((n + 2 * pos.length + t).log2 + 1)).map (fun b => (P a).val.testBit b)))
      ((n + 2 * pos.length + t).log2 + 1) i j ↔ nameOf n pos.length (extF P) i = j := by
  have fe : ∀ (a J : ℕ) (ha : a < n + 2 * pos.length + t) (hJ : J < n + 2 * pos.length + t),
      fieldEq ((List.finRange (n + 2 * pos.length + t)).flatMap (fun a =>
        (List.range ((n + 2 * pos.length + t).log2 + 1)).map (fun b => (P a).val.testBit b)))
        ((n + 2 * pos.length + t).log2 + 1) a J ↔ extF P a = J := by
    intro a J ha hJ
    have e : extF P a = (P ⟨a, ha⟩).val := extF_fin P ⟨a, ha⟩
    rw [fieldEq_iff (n + 2 * pos.length + t) (fun a => (P a).val) (fun a => (P a).isLt) a J ha hJ, e]
  unfold DecodeP.condF
  rw [fe i j (by omega) (by omega), ← cond_iff hP i j hi hj hij]
  apply or_congr Iff.rfl
  apply exists_congr; intro r; apply and_congr_right; intro hr
  rw [fe i (n + r) (by omega) (by omega), fe j (n + pos.length + r) (by omega) (by omega),
    fe i (n + pos.length + r) (by omega) (by omega), fe j (n + r) (by omega) (by omega)]

end cond

section valid

variable {n : ℕ} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

def FitsC (n : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)

def obsF (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (R S : Finset (Fin n)) : Bool :=
  f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))

def codeF (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : List Bool :=
  (pairsL n).map (fun z => obsF f {z.1, z.2} ∅)

def ValidF (s : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  (FitsC n f ∧ (∀ R ∈ pos, obsF f R ∅ = true) ∧ (∀ z ∈ neg, obsF f z.1 z.2 = false)) ∧
    ((codeF f).filter id).length = s

variable {pos neg}

theorem fits_binaryEval (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) :
    FitsC n (binaryEval p) :=
  (Circuits.L8_thm n hn (binaryEval p)).mpr ⟨p, ⟨hp, fun _ _ => rfl⟩, fun q hq =>
    binaryEval_injective hq.1 hp (funext fun x => funext fun y => (hq.2 x y).symm)⟩

theorem binaryEval_of_fits (hn : 2 ≤ n) (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (hf : FitsC n f) :
    ∃ p : Equiv.Perm (Fin n), Function.Involutive p ∧ f = binaryEval p := by
  obtain ⟨p, ⟨hp, hfp⟩, -⟩ := (Circuits.L8_thm n hn f).mp hf
  exact ⟨p, hp, funext fun x => funext fun y => hfp x y⟩

theorem obs_pair (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) (z : Fin n × Fin n) (hz : z.1 < z.2) :
    obsF (binaryEval p) {z.1, z.2} ∅ = decide (p z.1 = z.2) := by
  have h := pair_probe p hp z hz
  have e : (fun j : Fin n => decide (j ∈ (∅ : Finset (Fin n)))) = (fun _ => false) := by
    funext j; simp
  unfold obsF
  rw [e, Bool.eq_iff_iff, decide_eq_true_iff]
  rw [show (fun i => decide (i ∈ ({z.1, z.2} : Finset (Fin n)))) = (fun i => decide (i ∈ pairEnds z)) from rfl, h]
  simp [edgesOf, hz]

theorem code_binaryEval (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) :
    codeF (binaryEval p) = (pairsL n).map (fun z => decide (p z.1 = z.2)) := by
  unfold codeF
  apply List.map_congr_left
  intro z hz
  exact obs_pair p hp z ((mem_pairsL z).mp hz)

theorem code_inj {p q : Equiv.Perm (Fin n)} (hp : Function.Involutive p) (hq : Function.Involutive q)
    (h : (pairsL n).map (fun z => decide (p z.1 = z.2)) = (pairsL n).map (fun z => decide (q z.1 = z.2))) :
    p = q := by
  apply edgesOf_injective hp hq
  have hm := List.map_inj_left.mp h
  ext e
  simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨he, h1⟩
    have := hm e ((mem_pairsL e).mpr he)
    simp only [h1, decide_true] at this
    exact ⟨he, of_decide_eq_true this.symm⟩
  · rintro ⟨he, h1⟩
    have := hm e ((mem_pairsL e).mpr he)
    simp only [h1, decide_true] at this
    exact ⟨he, of_decide_eq_true this⟩

theorem code_count (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) :
    ((codeF (binaryEval p)).filter id).length =
      (Finset.univ.filter (fun z : Fin n × Fin n => z.1 < z.2 ∧ p z.1 = z.2)).card := by
  rw [code_binaryEval p hp, List.filter_map, List.length_map, length_filter_pairsL]
  congr 1

theorem valid_of_hist (hn : 2 ≤ n) {s : ℕ} (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p)
    (hpos : ∀ R ∈ pos, ∃ e ∈ edgesOf p, pairEnds e ⊆ R)
    (hneg : (∀ z ∈ neg, Disjoint z.1 z.2) ∧ edgesOf p ⊆ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => e.1 < e.2 ∧ ∀ z ∈ neg, ¬ pairEnds e ⊆ z.1 ∧ ¬ pairEnds e ⊆ z.2))
    (hs : (edgesOf p).card = s) : ValidF pos neg s (binaryEval p) := by
  refine ⟨⟨fits_binaryEval hn p hp, fun R hR => ?_, (negative_rows p hp neg).mpr hneg⟩, ?_⟩
  · unfold obsF
    rw [eval_rows p hp]
    exact Or.inr (Or.inl (hpos R hR))
  · rw [code_count p hp]; exact hs

theorem vp_of_valid (hn : 2 ≤ n) {s : ℕ} {f : (Fin n → Bool) → (Fin n → Bool) → Bool}
    (hv : ValidF pos neg s f) :
    ∃ p : Equiv.Perm (Fin n), f = binaryEval p ∧ VP pos neg p ∧ feasible pos neg s ∧
      (Finset.univ.filter (fun z : Fin n × Fin n => z.1 < z.2 ∧ p z.1 = z.2)).card = s := by
  obtain ⟨⟨hfit, hpos, hneg⟩, hcnt⟩ := hv
  obtain ⟨p, hp, rfl⟩ := binaryEval_of_fits hn f hfit
  have hpos' : ∀ R ∈ pos, ∃ e ∈ edgesOf p, pairEnds e ⊆ R := by
    intro R hR
    have := hpos R hR
    unfold obsF at this
    rw [eval_rows p hp] at this
    rcases this with h | h | h
    · exact absurd (Finset.disjoint_empty_right R) h
    · exact h
    · obtain ⟨e, _, he⟩ := h
      exact absurd (he (show e.1 ∈ pairEnds e by simp [pairEnds])) (Finset.notMem_empty _)
  have hneg' := (negative_rows p hp neg).mp hneg
  have hc : (Finset.univ.filter (fun z : Fin n × Fin n => z.1 < z.2 ∧ p z.1 = z.2)).card = s := by
    rw [← code_count p hp]; exact hcnt
  have vp : VP pos neg p := by
    refine ⟨hp, fun R hR => ?_, fun i hi => ?_⟩
    · obtain ⟨e, he, hsub⟩ := hpos' R hR
      simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨e.1, hsub (by simp [pairEnds]), ?_, ?_⟩
      · rw [he.2]; exact he.1.ne'
      · rw [he.2]; exact hsub (by simp [pairEnds])
    · refine ⟨hi.symm, fun z hz => ?_⟩
      rcases lt_or_gt_of_ne hi with h | h
      · have he : (p i, i) ∈ edgesOf p := by simp [edgesOf, h, hp i]
        have := (Finset.mem_filter.mp (hneg'.2 he)).2.2 z hz
        simp only [pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff] at this
        exact ⟨fun ⟨a, b⟩ => this.1 ⟨b, a⟩, fun ⟨a, b⟩ => this.2 ⟨b, a⟩⟩
      · have he : (i, p i) ∈ edgesOf p := by simp [edgesOf, h]
        have := (Finset.mem_filter.mp (hneg'.2 he)).2.2 z hz
        simp only [pairEnds, Finset.insert_subset_iff, Finset.singleton_subset_iff] at this
        exact ⟨fun ⟨a, b⟩ => this.1 ⟨a, b⟩, fun ⟨a, b⟩ => this.2 ⟨a, b⟩⟩
  have feas : feasible pos neg s := by
    refine ⟨fun R hR => ?_, hneg'.1, ?_, fun a b c hb hc' => ?_⟩
    · obtain ⟨i, hi, hne, hpi⟩ := vp.hit R hR
      have hsub : ({i, p i} : Finset (Fin n)) ⊆ R := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : ({i, p i} : Finset (Fin n)).card = 2 := Finset.card_pair hne.symm
      calc 2 = ({i, p i} : Finset (Fin n)).card := h2.symm
        _ ≤ R.card := Finset.card_le_card hsub
    · have := two_cycles p hp
      omega
    · rw [← vp.forced_eq hb, ← vp.forced_eq hc']
  exact ⟨p, rfl, vp, feas, hc⟩

theorem fix_card (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) {s : ℕ}
    (hc : (Finset.univ.filter (fun z : Fin n × Fin n => z.1 < z.2 ∧ p z.1 = z.2)).card = s) :
    Fintype.card {z : Fin n // p z = z} = n - 2 * s := by
  rw [Fintype.card_subtype]
  have := two_cycles p hp
  omega

end valid

theorem total_count {α β : Type*} [Fintype α] [Fintype β] (φ : α → β) (m : ℕ)
    (h : ∀ b : β, Nat.card {a // φ a = b} = m) : Nat.card α = m * Nat.card β := by
  classical
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm, Nat.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  ring

end PEqualNP.Outside.L_meta_32581_aux.GlueA

namespace PEqualNP.Outside.L_meta_32581_aux.PartA

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal Lib.Machines Comb Fo Gad WriteP DecodeP GlueA
open PEqualNP.Outside.L_meta_32581_aux.Core

def PerfectS (k : ℕ) (G : Fin k → Fin k → Bool) (P : Equiv.Perm (Fin k)) : Prop :=
  Function.Involutive P ∧ ∀ i, P i ≠ i ∧ G (min i (P i)) (max i (P i)) = true

def fieldsS (k : ℕ) (P : Equiv.Perm (Fin k)) : Bits :=
  (List.finRange k).flatMap (fun i => (List.range (k.log2 + 1)).map (fun h => (P i).val.testBit h))

section A

variable {n : ℕ} (s : ℕ) {pos : List (Finset (Fin n))} {neg : List (Finset (Fin n) × Finset (Fin n))}

theorem nameInv_invol {t : ℕ} {P : ℕ → ℕ} (hP : PM pos neg t P) : Function.Involutive (nameInv hP) :=
  Function.Involutive.toPerm_involutive _

theorem decode_out {P : Equiv.Perm (Fin (n + 2 * pos.length + (n - 2 * s)))}
    (hP : PM pos neg (n - 2 * s) (extF P)) (hn : 0 < n) :
    decode (packedInput s pos neg (fieldsS _ P)) = codeF (binaryEval (nameInv hP)) := by
  rw [decode_spec, code_binaryEval (nameInv hP) (nameInv_invol hP)]
  have hW : (kOf s pos).bits.length = (n + 2 * pos.length + (n - 2 * s)).log2 + 1 :=
    q175 _ (by unfold kOf; omega)
  rw [hW]
  apply List.map_congr_left
  intro z hz
  have hlt := (mem_pairsL z).mp hz
  apply decide_eq_decide.mpr
  refine (condF_iff hP z.1.val z.2.val z.1.isLt z.2.isLt hlt).trans ?_
  rw [Fin.ext_iff, nameInv_apply]

theorem out_iff {P : Equiv.Perm (Fin (n + 2 * pos.length + (n - 2 * s)))}
    (hP : PM pos neg (n - 2 * s) (extF P)) (hn : 0 < n) (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) :
    decode (packedInput s pos neg (fieldsS _ P)) = codeF (binaryEval p) ↔
      ∀ z : Fin n, nameOf n pos.length (extF P) z.val = (p z).val := by
  rw [decode_out s hP hn, code_binaryEval (nameInv hP) (nameInv_invol hP), code_binaryEval p hp]
  constructor
  · intro h z
    have e := code_inj (nameInv_invol hP) hp h
    exact (nameInv_apply hP z).symm.trans (congrArg (fun q : Equiv.Perm (Fin n) => (q z).val) e)
  · intro h
    have e : nameInv hP = p := Equiv.ext fun z => Fin.ext ((nameInv_apply hP z).trans (h z))
    rw [e]

open Classical in
theorem fiber_card (hn : 2 ≤ n) (hd : Deg pos)
    {f : (Fin n → Bool) → (Fin n → Bool) → Bool} (hv : ValidF pos neg s f) :
    Nat.card {P : Equiv.Perm (Fin (n + 2 * pos.length + (n - 2 * s))) //
      PerfectS _ (Gk pos neg (n - 2 * s)) P ∧ decode (packedInput s pos neg (fieldsS _ P)) = codeF f} =
      (n - 2 * s).factorial := by
  obtain ⟨p, rfl, vp, -, hc⟩ := vp_of_valid hn hv
  rw [← fib_card hd vp (fix_card p vp.inv hc)]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hP, ho⟩
    exact ⟨hP, (out_iff s (pm_of_perfect hP) (by omega) p vp.inv).mp ho⟩
  · rintro ⟨hP, hz⟩
    exact ⟨hP, (out_iff s (pm_of_perfect hP) (by omega) p vp.inv).mpr hz⟩

open Classical in
theorem total_card (hn : 2 ≤ n) (h3 : ∀ R ∈ pos, R.card ≤ 3) (hd : Deg pos) (hf : feasible pos neg s) :
    Nat.card {P : Equiv.Perm (Fin (n + 2 * pos.length + (n - 2 * s))) // PerfectS _ (Gk pos neg (n - 2 * s)) P} =
      (n - 2 * s).factorial * Nat.card {f // ValidF pos neg s f} := by
  have hv : ∀ P : {P : Equiv.Perm (Fin (n + 2 * pos.length + (n - 2 * s))) //
      PerfectS _ (Gk pos neg (n - 2 * s)) P}, ValidF pos neg s (binaryEval (nameInv (pm_of_perfect P.2))) := by
    intro P
    obtain ⟨hinv, hpos, hneg, hs⟩ := nameInv_valid hd h3 hf rfl (pm_of_perfect P.2)
    exact valid_of_hist hn _ hinv hpos hneg hs
  refine total_count (fun P => ⟨binaryEval (nameInv (pm_of_perfect P.2)), hv P⟩) _ (fun b => ?_)
  obtain ⟨p, hbp, vp, -, -⟩ := vp_of_valid hn b.2
  rw [← fiber_card s hn hd b.2]
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight (fun a => ?_)).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  rw [Subtype.ext_iff]
  show binaryEval (nameInv (pm_of_perfect a.2)) = b.1 ↔ _
  rw [hbp, out_iff s (pm_of_perfect a.2) (by omega) p vp.inv]
  constructor
  · intro h z
    have e : nameInv (pm_of_perfect a.2) = p := binaryEval_injective (nameInv_invol _) vp.inv h
    exact (nameInv_apply (pm_of_perfect a.2) z).symm.trans
      (congrArg (fun q : Equiv.Perm (Fin n) => (q z).val) e)
  · intro h
    have e : nameInv (pm_of_perfect a.2) = p :=
      Equiv.ext fun z => Fin.ext ((nameInv_apply (pm_of_perfect a.2) z).trans (h z))
    exact congrArg binaryEval e

end A

open Classical in
theorem partA (n : ℕ) (hn : 2 ≤ n) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
    (h3 : ∀ R ∈ pos, R.card ≤ 3) (hd : Deg pos) (s : ℕ) (x : Bits) (hx : x = packedInput s pos neg []) :
    ∃ (k t : ℕ) (G : Fin k → Fin k → Bool),
      t ≤ n ∧ write x = rawHeader k ++ (pairsL k).map (fun z => G z.1 z.2) ∧ copies x = t.bits ∧
      (∀ P : Equiv.Perm (Fin k), PerfectS k G P → ∃ f, ValidF pos neg s f ∧ decode (x ++ fieldsS k P) = codeF f) ∧
      (∀ f, ValidF pos neg s f →
        Nat.card {P : Equiv.Perm (Fin k) // PerfectS k G P ∧ decode (x ++ fieldsS k P) = codeF f} = t.factorial) ∧
      Nat.card {P : Equiv.Perm (Fin k) // PerfectS k G P} = t.factorial * Nat.card {f // ValidF pos neg s f} := by
  subst hx
  have hxF : ∀ F : Bits, packedInput s pos neg [] ++ F = packedInput s pos neg F := by
    intro F; simp [packedInput, packedRows, packedNegative]
  simp only [hxF]
  by_cases hf : feasible pos neg s
  · refine ⟨n + 2 * pos.length + (n - 2 * s), n - 2 * s, Gk pos neg (n - 2 * s), by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [write_spec, if_pos hf]; rfl
    · rw [copies_spec, if_pos hf]
    · intro P hP
      obtain ⟨hinv, hpos, hneg, hs⟩ := nameInv_valid hd h3 hf rfl (pm_of_perfect hP)
      exact ⟨_, valid_of_hist hn _ hinv hpos hneg hs, decode_out s (pm_of_perfect hP) (by omega)⟩
    · intro f hv
      exact fiber_card s hn hd hv
    · exact total_card s hn h3 hd hf
  · refine ⟨1, 0, fun _ _ => false, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [write_spec, if_neg hf]; rfl
    · rw [copies_spec, if_neg hf]
    · intro P hP
      exact absurd (hP.2 0).2 (by simp)
    · intro f hv
      obtain ⟨_, _, _, feas, _⟩ := vp_of_valid hn hv
      exact absurd feas hf
    · have e1 : Nat.card {P : Equiv.Perm (Fin 1) // PerfectS 1 (fun _ _ => false) P} = 0 := by
        have : IsEmpty {P : Equiv.Perm (Fin 1) // PerfectS 1 (fun _ _ => false) P} :=
          ⟨fun P => absurd (P.2.2 0).2 (by simp)⟩
        exact Nat.card_of_isEmpty
      have e2 : Nat.card {f // ValidF pos neg s f} = 0 := by
        have : IsEmpty {f // ValidF pos neg s f} := ⟨fun f => by
          obtain ⟨_, _, _, feas, _⟩ := vp_of_valid hn f.2
          exact hf feas⟩
        exact Nat.card_of_isEmpty
      rw [e1, e2]; rfl

end PEqualNP.Outside.L_meta_32581_aux.PartA

namespace PEqualNP.Outside.L_meta_32581_aux.PartA

open PEqualNP.Outside.L_meta_32581_aux Writer Lib.Universal Lib.Machines Comb Core

theorem input_eq {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) :
    (List.replicate s true ++ [false]) ++ ((List.replicate n true ++ [false]) ++
      (List.replicate pos.length true ++ [false]) ++
      pos.flatMap (fun R : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ R))) ++
      (List.replicate neg.length true ++ [false]) ++
      neg.flatMap (fun z : Finset (Fin n) × Finset (Fin n) =>
        (List.finRange n).map (fun i => decide (i ∈ z.1)) ++ (List.finRange n).map (fun i => decide (i ∈ z.2)))) =
      packedInput s pos neg [] := by
  simp only [packedInput, packedRows, packedNegative, rawHeader, un, List.append_assoc, List.append_nil]
  rfl

end PEqualNP.Outside.L_meta_32581_aux.PartA

theorem PEqualNP.Outside.L_meta_32581 : (let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)

let bits := fun (w z : Nat) => (List.range w).map (fun h => z.testBit h)
let pairs := fun k : Nat => (List.finRange k).flatMap (fun i =>
    ((List.finRange k).filter (fun j => decide (i < j))).map (fun j => (i,j)))
let graph := fun (k : Nat) (G : Fin k → Fin k → Bool) =>
  header k ++ (pairs k).map (fun z => G z.1 z.2)
let perfect := fun (k : Nat) (G : Fin k → Fin k → Bool) (P : Equiv.Perm (Fin k)) =>
  Function.Involutive P ∧ ∀ i, P i ≠ i ∧ G (min i (P i)) (max i (P i)) = true
∃ write copies decode reverseQ : List Bool → List Bool,
  fast write ∧ fast copies ∧ fast decode ∧ fast reverseQ ∧
  (
∀ (n : Nat), 2 ≤ n →
  ∀ (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))),
  (∀ R ∈ pos, R.card ≤ 3) →
  (∀ i : Fin n, (pos.toFinset.filter (fun R => R.card = 3 ∧ i ∈ R)).card ≤ 2) →
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R S : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
  let fits := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false)

  let cells := (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
  let code := fun f : Fn => cells.map (fun z => obs f {z.1,z.2} ∅)
  let bank := fun R : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ R))
  let input := header n ++ header pos.length ++ pos.flatMap bank ++
    header neg.length ++ neg.flatMap (fun z => bank z.1 ++ bank z.2)

  ∀ s : Nat,
    let x := header s ++ input
    let valid := fun f : Fn => fits f ∧ ((code f).filter id).length = s
    ∃ (k t : Nat) (G : Fin k → Fin k → Bool),
      t ≤ n ∧ write x = graph k G ∧ copies x = t.bits ∧
      let out := fun P : Equiv.Perm (Fin k) => decode (x ++ (List.finRange k).flatMap
        (fun i => bits (k.log2+1) (P i).val))
      (∀ P, perfect k G P → ∃ f : Fn, valid f ∧ out P = code f) ∧
      (∀ f : Fn, valid f →
        Nat.card {P : Equiv.Perm (Fin k) // perfect k G P ∧ out P = code f} = t.factorial) ∧
      Nat.card {P : Equiv.Perm (Fin k) // perfect k G P} = t.factorial * Nat.card {f : Fn // valid f})
  ∧
  ∀ (v : Nat) (A : Fin v → Fin v → Bool),
    let k := v+2
    let target := (k+1)/2
    let E := ((pairs v).filter (fun z => A z.1 z.2)).map (fun z => (z.1.val,z.2.val))
    let ban := (pairs k).filter (fun z => decide ((z.1.val,z.2.val) ∉ (v,v+1)::E))
    let bank := fun R : Finset (Fin k) => (List.finRange k).map (fun i => decide (i ∈ R))
    let Fn := (Fin k → Bool) → (Fin k → Bool) → Bool
    let probe2 := fun (f : Fn) (z : Fin k × Fin k) =>
      f (fun i => decide (i = z.1 ∨ i = z.2)) (fun _ => false)
    let valid := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*k ∧
      PEqualNP.Represents.Represents (fun i j : Fin k => decide (i=j)) C ∧
      ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
      (∀ z ∈ ban, probe2 f z = false) ∧ ((pairs k).filter (probe2 f)).length = target
    reverseQ (graph v A) = header target ++ header k ++ header 0 ++ header ban.length ++
      ban.flatMap (fun z => bank {z.1,z.2} ++ bank ∅) ∧
    Nat.card {P : Equiv.Perm (Fin v) // perfect v A P} = Nat.card {f : Fn // valid f}) := by
  intro header fast bits pairs graph perfect
  refine ⟨PEqualNP.Outside.L_meta_32581_aux.WriteP.write, PEqualNP.Outside.L_meta_32581_aux.DecodeP.copies, PEqualNP.Outside.L_meta_32581_aux.DecodeP.decode, PEqualNP.Outside.L_meta_32581_aux.RevQ.reverseQ,
    PEqualNP.Outside.L_meta_32581_aux.WriteP.write_fast, PEqualNP.Outside.L_meta_32581_aux.DecodeP.copies_fast, PEqualNP.Outside.L_meta_32581_aux.DecodeP.decode_fast, PEqualNP.Outside.L_meta_32581_aux.RevQ.reverseQ_fast, ?_, ?_⟩
  · intro n hn pos neg h3 hd Fn obs fits cells code bank input s x valid
    exact PEqualNP.Outside.L_meta_32581_aux.PartA.partA n hn pos neg h3 hd s x (PEqualNP.Outside.L_meta_32581_aux.PartA.input_eq s pos neg)
  · intro v A k target E ban bank Fn probe2 valid
    exact ⟨PEqualNP.Outside.L_meta_32581_aux.RevQ.reverseQ_spec v A,
      (PEqualNP.Outside.L_meta_32581_aux.PartB.partB_card v A).trans (PEqualNP.Outside.L_meta_32581_aux.PartB.partB_valid_card v A).symm⟩
