import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_2827


private abbrev Pairs (t : Nat) := {p : Fin t × Fin t // p.1 < p.2}
private abbrev Names (t : Nat) := (Fin t × Fin 3) ⊕ (Pairs t × (Fin 3 × Fin 3))

private inductive Pin where
  | a | b | c | lo | mid
  deriving DecidableEq

private instance : Fintype Pin := ⟨{.a,.b,.c,.lo,.mid},fun p => by cases p <;> decide⟩

private inductive Rule where
  | alternating | lower | upper | lowerBound | upperBound | negative | central
  deriving DecidableEq

private instance : Fintype Rule := ⟨{.alternating,.lower,.upper,.lowerBound,.upperBound,.negative,.central},
  fun r => by cases r <;> decide⟩

private inductive N (t : Nat) where
  | fixed (i : Fin 3) | port (i : Fin t) | localBit (i : Fin t) (p : Pin)
  | spare (j : Names t) (side : Bool)
  deriving DecidableEq, Fintype

private inductive E (t : Nat) where
  | rise (i : Fin 2) | clamp (i : Fin t) (p : Pin) | bound (j : Names t) (side : Bool)
  | rule (i : Fin t) (r : Rule) | demand (j : Names t) (side : Bool) | toggle (j : Names t)
  deriving DecidableEq, Fintype

private inductive Mode where | rise | nondec | unit deriving DecidableEq
private def menu : Mode → Finset Int
  | .rise => {1}
  | .nondec => {0,1}
  | .unit => {-1,1}

private def indicator (c : Fin 3) : Pin := if c=0 then .lo else if c=1 then .mid else .b
private def refNode {t : Nat} (j : Names t) (s : Bool) : N t :=
  match j with
  | .inl (i,c) => if s then .fixed 1 else .localBit i (indicator c)
  | .inr (p,a,b) => if s then .localBit p.val.2 (indicator b) else .localBit p.val.1 (indicator a)

private def ruleDesc {α : Type} (v : α) (f : Pin → α) : Rule → α × α × Mode
  | .alternating => (v,f .a,.unit)
  | .lower => (f .b,v,.nondec)
  | .upper => (f .c,v,.nondec)
  | .lowerBound => (f .b,f .a,.nondec)
  | .upperBound => (f .mid,f .c,.nondec)
  | .negative => (f .c,f .lo,.unit)
  | .central => (f .a,f .mid,.unit)

private def desc {t : Nat} : E t → N t × N t × Mode
  | .rise i => (.fixed i.castSucc,.fixed i.succ,.rise)
  | .clamp i p => (.fixed 0,.localBit i p,.nondec)
  | .bound j s => (.fixed 0,.spare j s,.nondec)
  | .rule i r => ruleDesc (.port i) (.localBit i) r
  | .demand j s => (refNode j s,.spare j s,.nondec)
  | .toggle j => (.spare j false,.spare j true,.unit)

private def tagG {t : Nat} : E t → Option (Names t)
  | .toggle j => some j
  | _ => none

private def fits {t : Nat} (release : Names t → Bool) (h : N t → Int) (e : E t) :=
  let d := desc e
  h d.2.1-h d.1 ∈ menu d.2.2 ∨ (h d.2.1 = h d.1 ∧ (tagG e).elim false release = true)

private def level (b : Bool) : Int := if b then 0 else -1
private def valBit (x : Fin 3) : Pin → Int
  | .a => level (decide (x≠1))
  | .b => level (decide (x=2))
  | .c => level (decide (x≠0))
  | .lo => level (decide (x=0))
  | .mid => level (decide (x=1))

private theorem indicator_val (x y : Fin 3) : valBit x (indicator y) = level (decide (x=y)) := by
  fin_cases x <;> fin_cases y <;> decide

private theorem rule_val (x : Fin 3) (r : Rule) :
    let d := ruleDesc ((x.val : Int)-1) (valBit x) r
    d.2.1-d.1 ∈ menu d.2.2 := by
  fin_cases x <;> cases r <;> decide

private theorem rule_force (x : Fin 3) (f : Pin → Int)
    (hb : ∀ j, f j = -1 ∨ f j = 0)
    (hr : ∀ r, let d := ruleDesc ((x.val : Int)-1) f r; d.2.1-d.1 ∈ menu d.2.2)
    (y : Fin 3) : f (indicator y) = level (decide (x=y)) := by
  have h1 := hr Rule.alternating
  have h2 := hr Rule.lower
  have h3 := hr Rule.upper
  have h4 := hr Rule.lowerBound
  have h5 := hr Rule.upperBound
  have h6 := hr Rule.negative
  have h7 := hr Rule.central
  have a := hb Pin.a
  have b := hb Pin.b
  have c := hb Pin.c
  have lo := hb Pin.lo
  have mid := hb Pin.mid
  simp [ruleDesc,menu] at h1 h2 h3 h4 h5 h6 h7
  fin_cases x <;> fin_cases y <;> norm_num [indicator,level] at * <;> omega

private def needs {t : Nat} (assn : Fin t → Fin 3) (j : Names t) (s : Bool) : Bool :=
  match j with
  | .inl (i,c) => if s then true else decide (assn i=c)
  | .inr (p,a,b) => if s then decide (assn p.val.2=b) else decide (assn p.val.1=a)

private def spareValue (l r s : Bool) : Int := level (if s then !l || r else l)
private def model {t : Nat} (assn : Fin t → Fin 3) : N t → Int
  | .fixed i => (i.val : Int)-1
  | .port i => ((assn i).val : Int)-1
  | .localBit i p => valBit (assn i) p
  | .spare j s => spareValue (needs assn j false) (needs assn j true) s

private theorem model_ref {t : Nat} (a : Fin t → Fin 3) (j : Names t) (s : Bool) :
    model a (refNode j s) = level (needs a j s) := by
  rcases j with ⟨i,c⟩ | ⟨p,c,d⟩ <;> cases s <;> simp [model,refNode,needs,indicator_val,level]

private def supported {t : Nat} (rel : Names t → Bool) (a : Fin t → Fin 3) :=
  ∀ j, needs a j false = true → needs a j true = true → rel j = true

private theorem support_iff {t : Nat} (rel : Names t → Bool) (a : Fin t → Fin 3) :
    supported rel a ↔ (∀ i, rel (.inl (i,a i)) = true) ∧
      ∀ ij : Pairs t, rel (.inr (ij,(a ij.val.1,a ij.val.2))) = true := by
  constructor
  · intro h
    exact ⟨fun i => h _ (by simp [needs]) rfl,fun ij => h _ (by simp [needs]) (by simp [needs])⟩
  · rintro ⟨h1,h2⟩ (⟨i,c⟩ | ⟨p,c,d⟩) l r
    · simp [needs] at l; subst c; exact h1 i
    · simp [needs] at l r; subst c; subst d; exact h2 p

private theorem bit_values (x : Fin 3) (p : Pin) : valBit x p = -1 ∨ valBit x p = 0 := by
  fin_cases x <;> cases p <;> decide

private theorem spare_values (l r s : Bool) : spareValue l r s = -1 ∨ spareValue l r s = 0 := by
  cases l <;> cases r <;> cases s <;> decide

private theorem model_bounds {t : Nat} (a : Fin t → Fin 3) (n : N t) :
    -1 ≤ model a n ∧ model a n ≤ 1 := by
  cases n with
  | fixed i => dsimp [model]; omega
  | port i => dsimp [model]; have := (a i).isLt; omega
  | localBit i p => have := bit_values (a i) p; dsimp [model]; omega
  | spare j s => have := spare_values (needs a j false) (needs a j true) s; dsimp [model]; omega

private theorem model_fits {t : Nat} (a : Fin t → Fin 3) (rel : Names t → Bool)
    (hs : supported rel a) (e : E t) : fits rel (model a) e := by
  cases e with
  | rise i => fin_cases i <;> left <;> norm_num [model,desc,menu]
  | clamp i p =>
    left
    have := bit_values (a i) p
    simp [desc,model,menu]; omega
  | bound j s =>
    left
    have := spare_values (needs a j false) (needs a j true) s
    simp [desc,model,menu]; omega
  | rule i r =>
    left
    have h := rule_val (a i) r
    cases r <;> exact h
  | demand j s =>
    left
    change model a (.spare j s) - model a (refNode j s) ∈ menu .nondec
    rw [model_ref]
    cases s <;> cases h1 : needs a j false <;> cases h2 : needs a j true <;>
      simp [model,spareValue,level,h1,h2,menu]
  | toggle j =>
    have imp := hs j
    cases h1 : needs a j false <;> cases h2 : needs a j true <;>
      simp_all [fits,desc,tagG,model,spareValue,level,menu]

private theorem anchors {t : Nat} {rel : Names t → Bool} {h : N t → Int}
    (hb : ∀ n, -1 ≤ h n ∧ h n ≤ 1) (hf : ∀ e, fits rel h e)
    (i : Fin 3) : h (.fixed i) = (i.val : Int)-1 := by
  have h1 := hf (.rise 0)
  have h2 := hf (.rise 1)
  have lo := (hb (.fixed 0)).1
  have hi := (hb (.fixed 2)).2
  have e1 : h (.fixed 1) - h (.fixed 0) = 1 := by simpa [fits,desc,tagG,menu] using h1
  have e2 : h (.fixed 2) - h (.fixed 1) = 1 := by simpa [fits,desc,tagG,menu] using h2
  fin_cases i <;> norm_num <;> omega

private theorem on_bits {t : Nat} {rel : Names t → Bool} {h : N t → Int}
    (ha : h (.fixed 0) = -1) (hf : ∀ e, fits rel h e) :
    (∀ i p, h (.localBit i p) = -1 ∨ h (.localBit i p) = 0) ∧
      ∀ j s, h (.spare j s) = -1 ∨ h (.spare j s) = 0 := by
  constructor
  · intro i p
    have hh := hf (.clamp i p)
    simp [fits,desc,tagG,menu,ha] at hh
    omega
  · intro j s
    have hh := hf (.bound j s)
    simp [fits,desc,tagG,menu,ha] at hh
    omega

private theorem extract {t : Nat} (a : Fin t → Fin 3) (rel : Names t → Bool)
    (h : N t → Int) (hb : ∀ n, -1 ≤ h n ∧ h n ≤ 1) (hf : ∀ e, fits rel h e)
    (hp : ∀ i, h (.port i) = ((a i).val : Int)-1) : supported rel a := by
  have ha : h (.fixed 0) = -1 := by simpa using anchors hb hf 0
  have h1 : h (.fixed 1) = 0 := by simpa using anchors hb hf 1
  obtain ⟨localRange,spareRange⟩ := on_bits ha hf
  have indicatorH (i : Fin t) (c : Fin 3) :
      h (.localBit i (indicator c)) = level (decide (a i = c)) := by
    apply rule_force (a i) (fun p => h (.localBit i p)) (localRange i) _ c
    intro r
    have hh := hf (.rule i r)
    cases r <;> simpa [fits,desc,tagG,ruleDesc,hp] using hh
  have read (j : Names t) (s : Bool) : h (refNode j s) = level (needs a j s) := by
    rcases j with ⟨i,c⟩ | ⟨p,c,d⟩ <;> cases s <;>
      simp [refNode,needs,indicatorH,h1,level]
  have force (j : Names t) (s : Bool) (req : needs a j s = true) : h (.spare j s) = 0 := by
    have hh := hf (.demand j s)
    have hr := spareRange j s
    simp [fits,desc,tagG,menu,read,req,level] at hh
    omega
  intro j l r
  have hh := hf (.toggle j)
  simpa [fits,desc,tagG,menu,force j false l,force j true r] using hh

private def levelsG {t : Nat} : N t → Fin 2 → Int
  | .fixed i, _ => (i.val : Int)-1
  | _,b => (b.val : Int)-1

private theorem two_levels {t : Nat} {rel : Names t → Bool} {h : N t → Int}
    (hb : ∀ n, -1 ≤ h n ∧ h n ≤ 1) (hf : ∀ e, fits rel h e) (n : N t)
    (hp : ∀ i, N.port i ≠ n) : ∃ b, h n = levelsG n b := by
  have ha : h (.fixed 0) = -1 := by simpa using anchors hb hf 0
  obtain ⟨lc,sp⟩ := on_bits ha hf
  cases n with
  | fixed i => exact ⟨0,anchors hb hf i⟩
  | port i => exact (hp i rfl).elim
  | localBit i p =>
    rcases lc i p with hl|hl
    · exact ⟨0,hl⟩
    · exact ⟨1,hl⟩
  | spare j s =>
    rcases sp j s with hl|hl
    · exact ⟨0,hl⟩
    · exact ⟨1,hl⟩

private theorem sizes (t : Nat) :
    Fintype.card (N t) ≤ 128*(t+1)^2 ∧ Fintype.card (E t) ≤ 128*(t+1)^2 := by
  have hp : Fintype.card (Pairs t) ≤ t*t := by
    simpa using (Fintype.card_le_of_injective (fun p : Pairs t => p.val) Subtype.val_injective)
  have pinC : Fintype.card Pin = 5 := by decide
  have ruleC : Fintype.card Rule = 7 := by decide
  rw [←Fintype.card_congr (N.proxyTypeEquiv t),←Fintype.card_congr (E.proxyTypeEquiv t)]
  simp [Names,pinC,ruleC]
  constructor <;> nlinarith only [hp,Nat.zero_le t,Nat.zero_le (t*t)]




private def spoke (z : Int) := ∃ f : Nat → Fin 3, f 0 = 0 ∧ f 6 = 0 ∧
  (∀ j < 6, f j ≠ f (j+1)) ∧ (∑ j ∈ Finset.range 6,
    if ((f j).val+1) % 3 = (f (j+1)).val then (1 : Int) else -1) = 6*z

private theorem spoke_iff (z : Int) : spoke z ↔ -1 ≤ z ∧ z ≤ 1 := by
  constructor
  · rintro ⟨f,_,_,_,hs⟩
    let d (j : Nat) : Int := if ((f j).val+1) % 3 = (f (j+1)).val then 1 else -1
    change ∑ j ∈ Finset.range 6, d j = 6*z at hs
    have hl : (∑ _j ∈ Finset.range 6, (-1 : Int)) ≤ ∑ j ∈ Finset.range 6, d j :=
      Finset.sum_le_sum fun j _ => by dsimp [d]; split <;> decide
    have hu : (∑ j ∈ Finset.range 6, d j) ≤ ∑ _j ∈ Finset.range 6, (1 : Int) :=
      Finset.sum_le_sum fun j _ => by dsimp [d]; split <;> decide
    rw [hs] at hl hu
    change -6 ≤ 6*z at hl
    change 6*z ≤ 6 at hu
    omega
  · rintro ⟨lo,hi⟩
    have casesZ : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases casesZ with rfl|rfl|rfl
    · refine ⟨fun j => Fin.ofNat 3 (2*j),rfl,rfl,?_,by decide⟩
      intro j hj; interval_cases j <;> decide
    · refine ⟨fun j => Fin.ofNat 3 (j % 2),rfl,rfl,?_,by decide⟩
      intro j hj; interval_cases j <;> decide
    · refine ⟨fun j => Fin.ofNat 3 j,rfl,rfl,?_,by decide⟩
      intro j hj; interval_cases j <;> decide

end PEqualNP.Outside.L_lib_2827

open PEqualNP.Outside.L_lib_2827 in
theorem PEqualNP.Outside.L_lib_2827 : ∀ t : Nat, let T := Fin t
  let Pair := {p : T × T // p.1 < p.2}
  let Name := (T × Fin 3) ⊕ (Pair × (Fin 3 × Fin 3))
  ∃ p q : Nat, p ≤ 128*(t+1)^2 ∧ q ≤ 128*(t+1)^2 ∧
    ∃ (port : T → Fin p) (u v : Fin q → Fin p) (base : Fin q → Finset Int)
        (tag : Fin q → Option Name) (levels : Fin p → Fin 2 → Int),
      Function.Injective port ∧ (∀ j : Name, ∃! e, tag e = some j) ∧
      (∀ e w, w ∈ base e → w.natAbs ≤ 1) ∧
      (∀ e j, tag e = some j → ∀ w, w ∈ base e ↔ w.natAbs = 1) ∧
      let real := fun (release : Name → Bool) (h : Fin p → Int) =>
        ∃ (f : Fin p → Nat → Fin 3) (mid : Fin q → Fin 3),
          (∀ i, f i 0 = 0 ∧ f i 6 = 0 ∧ (∀ j < 6, f i j ≠ f i (j+1)) ∧
            (∑ j ∈ Finset.range 6, if ((f i j).val+1) % 3 = (f i (j+1)).val then (1 : Int) else -1)
              = 6*h i) ∧
          ∀ e, mid e ≠ f (u e) 6 ∧ mid e ≠ f (v e) 6 ∧
            (h (v e)-h (u e) ∈ base e ∨
              (h (v e)=h (u e) ∧ (tag e).elim false release = true))
      (∀ h, real (fun _ => true) h → ∀ i, (∀ a, port a ≠ i) → ∃ b, h i = levels i b) ∧
      ∀ (release : Name → Bool) (c : T → Fin 3),
        ((∃ h, real release h ∧ ∀ i, h (port i) = ((c i).val : Int)-1) ↔
          (∀ i, release (.inl (i,c i)) = true) ∧
          ∀ ij : Pair, release (.inr (ij,(c ij.val.1,c ij.val.2))) = true) := by
  classical
  intro t T Pair Name
  let p := Fintype.card (N t)
  let q := Fintype.card (E t)
  let ns : N t ≃ Fin p := Fintype.equivFin _
  let es : E t ≃ Fin q := Fintype.equivFin _
  let port (i : T) := ns (N.port i)
  let u (e : Fin q) := ns (desc (es.symm e)).1
  let v (e : Fin q) := ns (desc (es.symm e)).2.1
  let base (e : Fin q) := menu (desc (es.symm e)).2.2
  let tag (e : Fin q) := tagG (es.symm e)
  let levels (i : Fin p) := levelsG (ns.symm i)
  have tag_eq {e : E t} {j : Name} (h : tagG e = some j) : e = .toggle j := by
    cases e <;> simp_all [tagG]
  refine ⟨p,q,(sizes t).1,(sizes t).2,port,u,v,base,tag,levels,?_,?_,?_,?_,?_⟩
  · intro i j he
    exact N.port.inj (ns.injective he)
  · intro j
    refine ⟨es (.toggle j),by simp [tag,tagG],?_⟩
    intro e he
    have h := congrArg es (tag_eq he)
    simpa using h
  · intro e w hw
    change w ∈ menu (desc (es.symm e)).2.2 at hw
    cases hm : (desc (es.symm e)).2.2 <;> simp [hm,menu] at hw <;> omega
  · intro e j he w
    have h := tag_eq he
    change w ∈ menu (desc (es.symm e)).2.2 ↔ w.natAbs = 1
    rw [h]
    simp [desc,menu]; omega
  intro real
  have bridge (rel : Name → Bool) (h : Fin p → Int) :
      real rel h ↔ (∀ a, -1 ≤ h (ns a) ∧ h (ns a) ≤ 1) ∧ ∀ e, fits rel (fun a => h (ns a)) e := by
    constructor
    · rintro ⟨f,mid,hf,he⟩
      constructor
      · intro a
        exact (spoke_iff _).mp ⟨f (ns a),hf (ns a)⟩
      · intro e
        have hg := (he (es e)).2.2
        simpa [fits,u,v,base,tag] using hg
    · rintro ⟨hb,he⟩
      have walks (i : Fin p) : spoke (h i) := by
        apply (spoke_iff _).mpr
        simpa using hb (ns.symm i)
      choose f hf using walks
      refine ⟨f,fun _ => 1,hf,?_⟩
      intro e
      refine ⟨?_,?_,?_⟩
      · rw [(hf _).2.1]; exact (by decide : (1 : Fin 3) ≠ 0)
      · rw [(hf _).2.1]; exact (by decide : (1 : Fin 3) ≠ 0)
      · exact he (es.symm e)
  constructor
  · intro h hh i hp
    obtain ⟨hb,hf⟩ := (bridge _ _).mp hh
    have hn (j : Fin t) : N.port j ≠ ns.symm i := by
      intro eq
      apply hp j
      simpa [port] using congrArg ns eq
    obtain ⟨b,he⟩ := two_levels hb hf (ns.symm i) hn
    exact ⟨b,by simpa [levels] using he⟩
  · intro rel a
    rw [← support_iff]
    constructor
    · rintro ⟨h,hh,hp⟩
      obtain ⟨hb,hf⟩ := (bridge _ _).mp hh
      exact extract a rel (fun n => h (ns n)) hb hf hp
    · intro hs
      let h := fun i => model a (ns.symm i)
      refine ⟨h,(bridge _ _).mpr ⟨?_,?_⟩,?_⟩
      · intro n
        simpa [h] using model_bounds a n
      · intro e
        simpa [h] using model_fits a rel hs e
      · intro i
        simp [h,port,model]
