import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95696__k12_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x1557155715571557155715571557155715571557155715571557155715571557
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x1111555555557777111155555555777711115555555577771111555555557777
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1555155715551557155515571555155715551557155515571555155715551557
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1555155515571557155515551557155715551555155715571555155515571557
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1111555555555757111155555555575711115555555557571111555555555757
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x1111555555555577111155555555557711115555555555771111555555555577
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1111155515551557111115551555155711111555155515571111155515551557
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1111155515551555111115551555155711111555155515551111155515551557
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (3, 2), (5, 4), (7, 6), (14, 6), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12)]
def r1sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 9, 11, 14, 13, 14]
def r2sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 8, 10, 10, 12, 12]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd5ebc12657e3d3b016bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555ff00f0f0ccccaaaa00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8d548d146884
  | 5, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa40fc4e72b695bf03b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8f80c7036800707f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

def isoMv_51 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (17, 1), (3, 2), (5, 4), (7, 6), (14, 6), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (17, 16), (19, 18), (21, 20), (23, 22), (30, 22), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28)]
def r1sG : List Nat := [3, 5, 9, 17, 3, 5, 7, 14, 9, 11, 14, 13, 14, 17, 19, 21, 23, 30, 25, 27, 30, 29, 30]
def r2sG : List Nat := [1, 1, 1, 1, 2, 4, 6, 6, 8, 10, 10, 12, 12, 16, 18, 20, 22, 22, 24, 26, 26, 28, 28]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 4
  | 5 => 18
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2f845b5a1a7b9ca719dd1f6404d9e1a0
  | 5, 0 => 0xc8b3cb16be7f1274a7a7eaf97f482aa15b28a22252b9fb644f6731104782c8ca33897160333979262a8fa6f12515df972493e57c10de97a00c5ebf74025ddde9018b178b003e5578
  | 6, 0 => 0xb762f0af599be9b2569c8b90564c935634c45f93202fbf5614e17f6b09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaa00ff00ff00f0f0f0f0eeeeeeccffffff00f0a0f0a0ccccccccaaaaaaaa
  | 0, 1 => 0xff88ff88ffff0000fffffcfcffffcccc00ff00ffffffffcccc00cc00ffaaffaa
  | 0, 2 => 0xfcfcfcfcc0c0c0c0ffffc0c0f000f000fffff0f0555555550f0f0f0f000000ff
  | 0, 3 => 0xfff0fff0ffff5555ffffa0a0eeeeeeee88888888aaaa8888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x515204414274314804188204
  | 5, 0, 0 => 0xd98a102b8c5d654c50830ae35ec05718328ad4c5081666a040b3304115618a192b8208ad4c50820ae79420571841028d050815a62840ac2840b5
  | 5, 0, 1 => 0x3862840bc314325
  | 6, 0, 0 => 0x1c6284126038c10455c62d0206718a104580c314205718a106580e314325720c50819dd314206
  | 7, 0, 0 => 0xe314205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5bd619f87e139ce717fffddffff19ce738adab68adeb7f
  | 0, 1 => 0xfebfabff8023fff7dfff6d903c0f7ffff76d0b407fffff
  | 0, 2 => 0xf7bde74c5303ffa64721c80fff9d54852006318e800073
  | 0, 3 => 0x3fcff37ff488ffd0d5fffffc4a128ade259
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f07c031cc701b46d0fffe01806000da36800000f
  | 0, 1 => 0xf83e01ff8003fff787fe6d007c1ffffff40c03007c1f0f
  | 0, 2 => 0xf7bde00c0303ff060601800fff1c1ffffc0e338f8000ff
  | 0, 3 => 0x3fcff07ffff0ffc0006d1b7c00000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbc1c13b
  | 5, 0 => 0xd6c55152a9e7270150e1ccfb3f47ba2427b9bfe11f16380d1b7fbb99165c1b56
  | 6, 0 => 0xe0fa09f4b98e8086b41bdfa3a78f08148fd54a8762f720361f16380d1e29e5df
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x21002100a100000061000000a1000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_55 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_59 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (17, 1), (33, 1), (3, 2), (5, 4), (7, 6), (14, 6), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (17, 16), (19, 18), (50, 18), (21, 20), (23, 22), (30, 22), (54, 22), (25, 24), (27, 26), (30, 26), (58, 26), (29, 28), (30, 28), (33, 32), (35, 34), (50, 34), (37, 36), (39, 38), (46, 38), (54, 38), (41, 40), (43, 42), (46, 42), (58, 42), (45, 44), (46, 44), (49, 48), (50, 48), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [3, 5, 9, 17, 33, 3, 5, 7, 14, 9, 11, 14, 13, 14, 17, 19, 50, 21, 23, 30, 54, 25, 27, 30, 58, 29, 30, 33, 35, 50, 37, 39, 46, 54, 41, 43, 46, 58, 45, 46, 49, 50, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [1, 1, 1, 1, 1, 2, 4, 6, 6, 8, 10, 10, 12, 12, 16, 18, 18, 20, 22, 22, 22, 24, 26, 26, 26, 28, 28, 32, 34, 34, 36, 38, 38, 38, 40, 42, 42, 42, 44, 44, 48, 48, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 42
  | 6 => 399
  | 7 => 543
  | 8 => 144
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x24a1e33c2222860c
  | 5, 0 => 0xdd1a5b1cb434601d70b770db6cce09b25f77576d5f066f155dc751505a60843e4c7fdf93493a544b43056429420575dc3d4f6ad73d3679313c5592423b36a49536915c6e363d7a6935812a4731b2fa9331418f2130c165282cee56c12c85bd5223c528b21ffc655e1f889a121ede97f31e77a6b01d6e59511bc397961b5a8f06172c0f5114507e32111ad1d80f4118100e08c4770db8c31f0acfc2f30915919105dd821d0307db65
  | 6, 0 => 0xc58b7a50c3c989a0c340a220c2133e40bb7f2590af1957c0aafe8600a93c95509db495009c51f7d09a7e2cd097cd0cb0918542609141e6f08f7f14308b6f5e5089575f808811ef4087fcca4087e8cfb0863ad99085de8d208007da207d8acc007c440f607b6517007904efe0767b9860762e86c0761645d0759c8220755190c07198c0706e4120e0669bc98060d28c705fcea2e05e376d104ebb28c04a98e20047be114044c50f704377401041b54f604000b37032e490f0318b0a802ec8607026bb60d024e3f61024022630238ea670224f41f015c8386014ae29b013248aa0120045100d2c4d700cda18300c78cfd00b7d2340070b0dc00294f09001b1c23
  | 6, 1 => 0x16b7bd0716ab8c8d16904f3f165701d01642f6d31615b49115ff171615ec3cf415c8eab715b8806c15a298ce15268f3614ab2a0914a588261482875a147afdd213c438e313ad68fa13829c251344276f133b127a1322afe8131b153c12cc4f7812aa215012982eeb1263f20b123931b212304d6111f3b8e911ef7e1e1183d4061173d32d10f4aee510d8f79d10c63b4a108351381067322d0f8aac2a0f86f3620f6b3e1a0f66ac310f3aec1d0f3815940f343e280f30aac10f09fad50efd143c0efc98350eccb7400eba320c0e6880cd0e64ef480e4b9e190e20febf0d891f440d7e81350d74abb10d57c8f50d562c310d4f50540cf9cfce0cf0b81f0caedf08
  | 6, 2 => 0x24b4f28b248274aa2445ca24243a19392417a42e2388d39f23620fd722fdda5c22f7085c22508f16215119652134fa5a212fa551212acd6b20b305612024b7602014f6ab1fd528dc1fb469791f7e81f01f7e79461f6262e51e71727d1e7093ff1e647ca01e6218d31e08e4c21dc1a4da1d9ea19e1d96d5ae1d73bbff1d2538f01cf0a5c71c9c172e1c8e2d581c7212bd1c69b91f1c59c61d1c09b4821c0316c31bf64b951bcd91ed1bbf33121bb172e21affc6121adb2ecb1abc21a51abc18e71a25eb4e19cc7a0b1975484819306b3e18efa0a518c54cbc18af80cd182b73cf17e9672d17bdadde1791727b1765f31f170db36c17015c7216e6d16616e53d67
  | 6, 3 => 0x36cb19c336ba91bb34bb21593476db063462eab93456a4b43428f131340267b433e6ad84336e3fe932e3492232dbe67d3296c21c322a2add321ca9e731c5695e31418f2130e5f21a30236ef03017f0302f7ad77c2f4ba42e2f387eb52f2978682ee256022ed593102ec077e72e5701362dec41802dd1ad8b2d68225b2d5b776f2d4ed0932cfd1e302cd147552bedc5d12b533c942af417682a6a54562a39884f2a0c93072a069c6a29aabd4a299109a428ae128a283dca8427e4a1a927e225bb27ae3ca32778a278275b738d275b014f272b4f07271970ac26ec7f9426dd07d1263f8ca325aea36e254f9c34253e0ff1253be3bf250a16ba24d836c724c2625e
  | 6, 4 => 0x50e448194f90cd664f5f97b54f5f424b4f1835854e875dd94e08c2864d8edfa44d0be7164cc807594cc706e34cad02654c6b89114c1374534c09692f4bef001a4b3c32f04afa77e04a0191eb4947355047d3629f475d2eb44716c15246fd83a046d972da4690b5cd466a84624528a29f43e4d1b543db06ab43c6a3d2431dbedf42de58b442cfc30942ad9c65427ba605422ec18641e4c16941b73a72417ecd764173263f4064dfc44012939f3fc6955a3f2774f63eb1d0ec3e8da0723df2511e3d6089e83d4823bb3d45543c3d2c04b03cd6190a3bf5e13b3bc1df953ba67adf3b6c5d693b5831383b3d395438c67c67383ef5c938235e01377e5c103703b4ad
  | 6, 5 => 0x9a6688a697f5086d97ef9c398f4b88a18f2f69968ecc6a278e1bc7d88911a7b28879260987632950816a7cf380de36de7f32b6d07e5fcb207d8e09817d30fc317cc0f22777ea51907758a99a772dd00776750a6b74297a2b72a0109a7259cf007101f94b6d7798196cb14bab69eb636169b7b87867d59b0167719b95670030236653eca7662669f86515081764b531c362e093cb62d767d960d5834a5fed01825f932b0a5f6342375f513ba35cf2a95d5c5d7eb05bfaef6059c60ea15986a995592c192358babd4e57c0fe855738c89657151ed657090ffe56b17784561cbc7f55e919ea55a765cb55473b14542c389553e3df355246d6cd519fe40d519309cb
  | 6, 6 => 0xfc02cecffad3ffe0f221ca1be80a176fde7a7c51dd1a5b1cd6a124a2d000bef7cf6ae6fbb83183a0b8156495b749d50ab434601db228fbcea41cad35
  | 7, 0 => 0x895d519088d0f52086df8bb08198c990801277907e5086e07ce1bcb07c8d1c2078d34d2075c6f1707595e580758d0260749dc2006e4120e06d1977a06a471e50686757b062c153d0620bd3c06094b0a05dba0bf05c6c8a205b8ad5a05b2eac505a82a2b055450540533fba60532d237050cdc2205032bb404e70ca904b7811a049fe583046f3483043f6445043d33b9041767240414a87703e0152903d235f903b1e82a03afd081034547c70331cac6031c85c9031029e102e42d5302db817802c4fbd3027b432e023de7c8022109190212a70a01d838ff01ace790018e690b015f4010014657c00129179e00f889f500d64fc300bd6281009978f5004aa5ad
  | 7, 1 => 0x13fda56313e889c513e34d8013ab2e5f138bc72e131fe96f131b153c12e4a74a12ddad3012d4145e1282c5d21269c4071227f09d1182c6e911664cfb115b2e17112ec5f511108452109959ad108dfb001082e40b0fcf05c80fb89c5c0f713d840f5e8c8c0f4d50c40f4b6df20efc98350efb34120eeac9300eccb7400e7871670e4719060e3c2cda0e1170b10de050250db9ad4e0da0d0280d2f75e70d17b2ad0d152e4a0cfdf2310cdeb64a0cd559e60cb2e1170c3025590c1f09b30c1b94cd0bdf8fea0ba2b5cf0b9e8c080a42d9150a3643350a0eeb5709dbbd9309bde8e1097f425509646595094a91aa0931d26308f7f14308c0717608c04d1d08ae6dda
  | 7, 2 => 0x1de93ccb1de210981db9edd31d9ebe2f1d64beba1d1ff9bc1d134ea11d0839f91cbc6c011c9989fe1c6686f61c3932451c166f5f1bf318101a977da81a63bf4d1a47a0421a181d6d19f944a419d8d66d19c79f4419bbf62c19ba77fe19729319196c97d41954cdfe194d07b4194a9f681937c6051929eff618fa400b18b4aa2b18b26e2218a064fc189eabce1892709818786d7f17ec8ed517e17fa417bc20f01796a807178e4e9e1765f31f17340f391714a0de17015c72170095b516e53d6716e4f06916c7550716c4ecbb165a2db3161b6076159b56a615653d68151f94c71515e26114dd7302149a4ea1148f3e3a1460b5921425a5261423670313ff4d94
  | 7, 3 => 0x2cdf28f32cd99b922ca409f32c64bf532c42fb072b77caf02b0c54332ae3339f2ad101ba2ac1bcd92ab0e0152a9e670e2a20277c29dab518290c466228fbb79628f2496d28d62a6228d0b9a82889e91d283bdc1f2813a62e27d6774d27c003a92773e48626dbc0be2679978f25fd7cc625d07e9b25c7bf3b259f1f6f2578e986256a2da725613c15254f9c3424bff09524946f0f2485e17f244c901023e1233a23cb2a4223b0b50723ac607e2328989d2308cf9f2261afbb218b094a2181ace62176a61621658ddb213b8299212acd6b2125b16720b14afe20aee6cc20448ff31ff483da1fcf4aa11eddb3ea1ec106fc1ebc9cbe1e9a33da1e69adb71df5c4f8
  | 7, 4 => 0x3c887e7e3c7bdb083b0bddbf3add98ba3a7c283e39a6d15b3918d83838e99df938ab270938a1d70b3839e430382a570f38168c59380acf45380892c337f78b6937b032a8376a4f69374100aa3722316636c90eb036817d763622fc1e35dc57f135c3171d34c7ce2534bb215934824e4b3456a4b433f5467333d8322e33bf6f8233b3dc6c333fecef332ff082329818b03278a3aa3276ea7c32681bf43260b7ac32534cc332008a2931be3162313eddd2311656bb3107d3ae30b123c53098c3813092a0e2308ead5a308b8d4b303adb3b2ff39f242fd90f922fcef3112f843a0a2f52df4e2edd7aa82e5701362ded15fc2dd5e4112d9b9f0a2d58ca852d4ca52a
  | 7, 5 => 0x4f8b1b0d4f09552f4eabf50f4dbdc7b54dae62e54d8edfa44cba213e4cad02654ca3de694c478f9c4bef9b8c4bcac3884b6d7f204b59e9114b4ef6a84b2460544aee95694ad05e494acd49174acc8af24aac3dc34a6b23fb4a4cd7ba49fffdd949cff87a495faea749473550486b9cc54819470e47960fd4470b4f5746a5aa93466a84624646e00c461e683b45379532451526ee44b0b53e448b5842447f138f4362abf24306b86b42f9159c42e4851042cfc30942b870d0423d3c4e41fb399c418147614173da3e4092948d3fd81e2b3f9f06203f775e1d3eb076c03e5416fa3e51fe3b3df6acf93dd895033dbce0d53d927cff3d71fd593cfa499c3cd56543
  | 7, 6 => 0x6ac1261e6aa02f9d69cae707689eda76680afefb67c32a596722ad0067068df5670425a96700302365dc2b3565b5e2c865819eda655c4e5a64ce772863965c286354dce762a89ff762626a1b6242053b61bfce0461bed9f3606da59b600403e25ff7d54a5fa2262d5e88f3ec5e2d20ca5e0044cb5dfc82eb5cd1d3785c9ba8d35c8704475c4850ef5c46243c5affc35a5abecab35a96d7c95a79a54a59f0f96259d88ff458f9f4ac581d9ded58039e4a5710d068562c1268560989cd55e35862557784d6557334945539a68b5438ec19530dd69552fe543752f219fd52afc257524cce5a51ccfdab514d96cf50fece0850fc017750f4e59f4fc4d3114fc4320d
  | 7, 7 => 0xaa820f7faa6baa8baa4f8b80a8d0e661a77db8c7a76199bca75d1072a632cacda1c22db69f67cab99bea9eb89a4707359a3d99a197ef9c3997956ff497897ebb977cddc1967edfc895aba284955b6f889244de838f0950aa8c3afb688c0b847c8b3b80918b277e8b8a5e23ca8574e5528387f4038339f19c827719248130b7407fd996ed7f2d59fd7ea0af847e4c27237e151cff7d42df457c3f68397c1ebfe47b5f89e47b1dd25f7ac9b1e87aa4be5f773d6e7876abcfae76a6eed2768fb0a37404923d739605b472eaa5b271faf0d171155ac46f9d17036e42516e6cfba4ef6ce2ddcd6c6ba2ae6c4406466c40dc156be1a7606b9ca6a46b408f3a6accd4e2
  | 7, 8 => 0xfdb3f8dffc02cecffad3ffe0f9552142f82530ccf5373f08ea5d0618e9e3dfc4e4386609dcc2d6ebd719f753d5eb2864d5cf0959d36c2b26d000bef7cf6ae6fbce4ad0efce317d5acce6e03ecc32a41fc9f8ee7ac8833829c6d9a3e1c61b1e54bea58f36ba47a138ba2b822db8fa157bb749d50aadcd7a96ab17e77b
  | 8, 0 => 0x2f1583e82ceb381e29ac839628f2496d27a4a9782781934226c74c062595651922b3913a220a9a9b21f40ce01eb180c41d42c60e1d3ebfa81cc1ea541c1160c61ae5543519edd2a919c2d805196939d2196926bf194d07b418bc18ae1773f91517237154159b56a6147ef837141f8fdd140ddc3213ec0a3313b478a2128177ed11b6e00f1106cdc7108a8de8108a262d10739a890ecd7e060eccb7400e9187990d4c5b2b0cda57470cd4669f0b8daa5b0af1fed60a9f6c030a5133e10a4a180909d69a710801277907e6419707a38906075d3abb06e4120e0626d8910544cdf604be9b5d02f5fddb025a06d301dd076b01c0cf2f0185e19d00f26ece002f4827
  | 8, 1 => 0x9d3b975e967edfc89542aab19244de838f9730f68f0950aa8ed4acb68c0b847c8b3625d884fccbd18077f7197f2d59fd7f1e4fa978e4f5a276abcfae74e1c74f73a4843a71e3fb2170e422b070227bd66ea16f056d7b8cdc6a20792e6722ad0062a89ff7619f6a456013f4555b1760205a448281592b668a555e780a53fc1e2653fb90b353ebb6ee52c6dafb4ca3de694c8d80f44716cec6448b58424488eff6414c63493fd89f2f3f643da43eb72f933e51fe3b3da3a9703da141243d88f5423d41059b3ce83b323ca49d893c5cd0913b6b92a33a9cdd1a386dc675380b1a5e376a4f6934bd92e333c0c9003357dd273265f7993263f9b8315f0dca3092a0e2
  | 8, 2 => 0xf8350b36f4643038ea5d0618e9e3dfc4e4386609ca5896e9c5742e9cc016ba9bba47a138ba2b822db7794bf6b749d50ab35ff266aa6baa8ba9536d8da77db8c7
  | 9, 0 => 0xba47a138b749d50ab03b1c5fa423463077cbd18269904ec962a89ff7448b58423ef2c9303e51fe3b242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaaaaaa8888ff00ff00ff00ff00f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeffffff00ffffff00fffffaaaf0a0f0a0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffffaaaaaa00ffffaaaaffffaaaaeeeeeecceeeeeeccffffffff88888888eeee0000eeee0000ee00ee00ee00ee00ffffaaaa88888888ffff0000ffff0000
  | 0, 2 => 0xf8f8f8f8f8f8f8f8fa00fa00fa00fa00eeeeeeeeececececffaaff88ffaaff88fafaf8f8fafaf8f8ffffffff00000000eeee8888eeee8888e0e0e0e0e0e0e0e0
  | 0, 3 => 0xffaaffaaffaaffaafafafaf0fafafaf0aaaaa0a0aaaaa0a0ffff0000aaaa0000eeeeeeeeeecceecc9999999999999999ffff8888ffff8888ff88ff88ff88ff88
  | 0, 4 => 0xffff0000ffff66666666666666666666666600000000ffa8ffa8ffa8ffa80f0f0f0f0f0f0f0f1111111111111111ffffaaaa00000000fafafafafafafafa
  | 0, 5 => 0xaaaaaaaa88888888fffffffff0f0f0f0fffff0f0ff00f00000000000ffffffffffffffffaaaa8888faaafaaafaa0faa0ffaaffaaffa0ffa00000777700007777
  | 0, 6 => 0xffffaa88ffffaa887777777700000000eeeeeeee00000000e8e8e8e8e8e8e8e8ffffffffff00ff00f0a0f0a0f0a0f0a0ffffffff99999999f1f1f1f1f1f1f1f1
  | 0, 7 => 0xff00fa00ff00fa3333333333333333aaaaa8a8aaaaa8a8fe00fe00fe00fe00aaaaaa00aaaaaa00f0f0f0f0f0a0f0a055555555555555550f0e0f0e0f0e0f0e
  | 0, 8 => 0xfefe0000fefe0000fafafafafaf0faf07777777777777777aaaa8888aaaa888800550055005f005f88888888888888887070707070707070ff11ff11ff11ff11
  | 0, 9 => 0x77777777ffff0000ffff444400ff00ff00ff00fffffff0f0fffff0f0fafafa00fafafa003333333333223322ff00ff00ee00ee00cccccccc88888888
  | 0, 10 => 0xffff0000aaaa3333333377777777cccccccccc00cc00ffffffffcccccccc4444444444444444ffffa8a8ffffa8a8a8a8a8a8a8a8a8a80077007700770077
  | 0, 11 => 0xeeeeeaeaeeeeeaeaffff1111ffff1111ffffffffffccffccffffffff000055550000ffff00003333ffccffccffccffcccc88cc88cc88cc887777000077770000
  | 0, 12 => 0x5555777755557777ffffff00f0f0f000000000ff000000ffffffffffa8a8a8a8ffffffff88888080444444cc444444cccccccdcdcccccdcdaa88aa88aa88aa88
  | 0, 13 => 0xffff0000fafa0000ff00ff00ff0cff0cf300f300f300f300cccccc88cccccc88ffffffff333333333333333333003300ff05ff05ff05ff05ff00ff0cff00ff0c
  | 0, 14 => 0xffffffffaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaa0aaaaaaa0ffaaffaaff88ff88faf8faf8faf8faf8ccccccccccc8ccc8ffff0000ffff0055ff55ff55ff55ff55
  | 0, 15 => 0xbbbbbbbbbbbbbbbb2222222222222222ffaaffa0ffaaffa000000000ffffaaaa3333333330303030fafafafaf8f8f8f8fffffffffcfcfcfcffff333300000000
  | 1, 0 => 0xfcfcfcfcfcfcfcfcc8c8c8c8c8c8c8c8ffffffffaaaaa0a0ffffffaa00000000eeeeececeeeeecec00ee00ee00ee00eeddddddddddddddddffee0000ffee0000
  | 1, 1 => 0xf0f0f0f0e0e0e0e0ffff0000333300000000000033333333aaa8aaa8aaa8aaa8aaaaaaaaaaaaa0a01111131311111313ffffffffaa88aa88ffffccccffffcccc
  | 1, 2 => 0xcccccccccc88cc88ffffffff33333300f0f0f0a0f0f0f0a00000eeee0000eeeeaaaa2222aaaa2222aaaaaaaaaa00aa0055555f5f55555f5f0707070707070707
  | 1, 3 => 0x5757575757575757ffffeeee00000000f0f0e0e0f0f0e0e00505050507070707aaaaaaaaa8a8a8a8555555ff555555ffffffffff11111111aaaaaaaaaaaa8888
  | 1, 4 => 0xff00ff00ee00ee00f300f300f300f3f030f030f030f030ffff5555ffff55550000555500007777ffff0000eeee000000330033003300330055005500550055
  | 1, 5 => 0xff00f300ff00f300ccccc8c8ccccc8c80303030303030303bbbbbb33bbbbbb33ffffaaaaffffaa00f8f8f8f0f8f8f8f0ffffffffaaa8aaa8f0f1f0f1f0f1f0f1
  | 1, 6 => 0xf0e0f0e0f0e0f0e0ffffffff33333030ccccccccc8c8c8c80f0a0f0a0f0a0f0afffffafa00000000fb00fb00fb00fb00f0f0f0f5f0f0f0f5ffffffff00110011
  | 1, 7 => 0xcccccc00cccccc000000555500005555f200f200f200f200ffffaaaaffffaa880000000000ff00ff00000000eeeeeeeef0f5f0f5f0f5f0f5ff33ff33ff30ff30
  | 1, 8 => 0xfffffffff3f3f3f30101010101010101ffaaffaaffaaffa0eeeeeeeceeeeeeecfffffff0fffffff0ccccccccc0c0c0c00f0f0f0a0f0f0f0a3333373733333737
  | 1, 9 => 0xf2f2f2f2f2f2f2f2ffffffccffffffccff33ff33ff33ff33cccc8888cccc88885555550055555500fefefefe00000000ffffffffddddddddffffccccffffc0c0
  | 1, 10 => 0xff03ff03ff03ff03ffffffffeeeeeeeeffffeeeeffffeeee0505050505050505ffffffffffaaffaaf0f0f0f0f5f5f5f5ffffffffffff0000ccccccccccccc0c0
  | 1, 11 => 0xfbfbfbfbfbfbfbfbfcfcfcfcfc00fc00000000000c0c0c0cfffffffffff0fff0fefefefefefefefeffffbbbbffffbbbbf5f5f5f5f5f5f5f5ccccccccccffccff
  | 1, 12 => 0xcc44cc44cc44cc445555555555005500ffffff00aaaaaa00ffffffffffffccccfff0fff0fff0fff0ffffaaaaffff8888f3f3f3f3f3f3f3f35555555577777777
  | 1, 13 => 0xffffffffffeeffeef4f4f4f4f4f4f4f43333303033333030000000000f0f0f0f0000333300003333ffffffffffffff0000000f0f00000f0fccccc0c0ccccc0c0
  | 1, 14 => 0xfffffffffffcfffc00000000000000ff3333333322222222fcfca8a8fcfca8a8fffffffffffff0f0555555555f5f5f5fababababababababffff3333ffff3333
  | 1, 15 => 0x555555555544554455445544ffeeffeeffeeffeefffffcfcfffffcfcffffffffffffffaafff3fff3fff3fff3000000002222222233333f3f33333f3f
  | 2, 0 => 0xffaacc88ffaacc88aaaaaaaa22222222ffff4444ffff44448888880088888800ffffffffffff8888ffffffaaffffffaaffff0000ffff5555ffff0000ffff0f0f
  | 2, 1 => 0x5555555544444444fffffffffffffff03232323232323232a2a2a2a2a2a2a2a2c4c4c4c4c4c4c4c4fffafffafffafffafcfcfcfcf8f8f8f8fff8fff8fff8fff8
  | 2, 2 => 0xeeeeeeeeee00ee00fffffafafffffafafffffffffafafafaff00ff00fa00fa00ff00ff33ff00ff330000000005050505ffffffffff55ff55ffffccccffff8888
  | 2, 3 => 0x5555ccccccccdddddddd0000000000330033ffffffffff33ff33ffffffffff88ff8800440044004400440000000000003333fffffffff8f8f8f8
  | 2, 4 => 0xffffffff777777773333330033333300fffcfffcfffcfffcf0f0f0fff0f0f0fffca8fca8fca8fca8eeeeeeeeeeaaeeaa000000aa000000aaffffc8c8ffffc8c8
  | 2, 5 => 0xffffffffffffaaaaffffffff55555555cccccccccccc8888fffefffefffefffeffffffffffff5555fdfdfdfdfdfdfdfdfffff8f8fffff8f8aaaaaaffaaaaaaff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x38180a0440180802004
  | 5, 0, 0 => 0x9020481702284810060d08d418190301444a2103080021d5090203e1e06a8481c1600875438060286c00a120c8180a1a509064301702284810160a801424080a04c08a120304420005078380c0506a808100600801418050582800a09040180a045
  | 5, 0, 1 => 0x188200c050d28480a110500142408030c034a120c8180a2650906016100028700c05020bd424080304034a2e018b402005040602e041628ac1c0602811418190301408a12040a8020050e0a40a010028300c05020a142406028984ea08030144c255
  | 5, 0, 2 => 0x2408030144ca12040180a1a5090dc64010028200c051b09942408030404ca210a01402005040602e041aa81c0c0500801424080c01068a330e0c802005
  | 6, 0, 0 => 0x90640c05021118240802804004360301408352109d82408030c808426040180200208b1810180280400366041000a01000b18240802804003f6090200c171c8f98240803080023d6090180a1b0009d824081e01402396070180a011d8b182408030e802396170700c2000801824080300400386
  | 6, 0, 1 => 0x401802001193d818080301402006091380c050080182418028007c2760902008421193582408200c002006090200c05020698244c0312c02006090642805008018240803014004a609020300500089824080c01484226090209205240018240623814003e6090200c46008e5824080c01408456
  | 6, 0, 2 => 0x90180a0422961824060280472576040182e04000b1818080b804004d6040182e04210b18240802828900062a0200c0500159824080305caa0062a0700c05000f9810060f004002c6060200c050014d8a40602804002c6090202c01001458241902804005060901820011c89d8982102804004d6
  | 6, 0, 3 => 0x60640c0502001818190301408426090200c052f909824050202884276091780c05021098ba12040c802006090600a0405801824180281016426078203e05008ed81006190d4020062e0200c010008d81e080301402396090640c011c88d82406028007c5b6090200c1300801824082d014b2396
  | 6, 0, 4 => 0x60203005008018240803014084260901840012889d8240803040723e6090380c050099d866660401402006090206401001958103500800464d6320204805008018c6080301402006090200c050018981006008006c416090dc0c05008e5824080301088236090200c0530801824080f804c0236
  | 6, 0, 5 => 0x9020dc050080185c12041b4003e6090203005360018d60803014006a6090202e0400135824080b810844d6091240a0b008018106902804002c6091480a01001358100a00800462c609020800521089824060584000426090580a011c89d8240834014020060902028010008d80a001f1344e2c6
  | 6, 0, 6 => 0x3b8200c050a9d980a350500400276090640c17008e58bc06028d402006090203e05009d5824083a01402396158200c05008018241c030c802006090180a001f0a18100639804002c6090200c053900182471030140200609020e032008e58246f030140239609020020011941810060b804004f6
  | 6, 0, 7 => 0x3b8200c011788d8240602a04a6276090700200119358248003014003e6090202c051c8f982406029fcfc27609020fa05000f98100600800467c6090200c20288f98d60803014007b60901816001f08d82408030c0723e609020e87a008018180602804005863c8700c05008018f008030007c236
  | 6, 0, 8 => 0x40180a3543001824080c05c0a046090200c0500229912080301408606441e00c05000f9824080b00400766040190e86000b190a080301506006420200c053600185c1c0301402396090200c05418e58241903014003e609020020011a09824080c01408006060200c040008d824080c01408426
  | 6, 0, 9 => 0x90200c2000a458240e3e81402006090180a04211618100600801202c6090200c8f02109824080b80400506470180a01002358ee0802804ec4d6090203e0500a3183206028106a006040180a361c8f983206028106a426090200c2000a2d81c2103014021d6040146a0a000f98240e030141a006
  | 6, 0, 10 => 0x90180a970009d81005021089a2c6090f00a0b00801824080301068006090643005000f9824080301068426040600a350080192c0803014003e6090210e1643001908080325402006090180a011ca518240803014c0226090205205000f98240803014fe9360907c0a014909d8245e0282802006
  | 6, 0, 11 => 0x2a0700c010008d824080f815243e6090200c050227d8240602810166064f0200c9d008018240803004009c6320200a0100135824180080046276090200c050226d818060280472276060200c1702001818080305c08426090203e0500a69932080301402006090210e8600135824080301408986
  | 6, 0, 12 => 0x2a0480c0b080018241c0c01402006090203e050da49842a40301402006090200c203b0f98100a08004002c6090180a010028d8240812014085160401808352108d824190281014006090182e010009d824a203014003e6040d4200100135824081900400a16090180a041789d8240802804c0a06
  | 6, 0, 13 => 0x40193a01000b18241c0323c02006548200c050080180200119344e2c6090200ca8008018241902804724d6090200ca5008e5824080280400a760902030001f08d82403040c8003e6108200c053600181040028d402006090200a0100299824520301408006040194a001f0b18661c0f81402006
  | 6, 0, 14 => 0x303206028114100500801042c6108200c95008018180803014aa0060301416001f0b18244c04058003e60401864001f0b1824ab0311802006090200caa008018240802810884d609020200100209824080311802006090204805000f9824080301408266090602e010009d8ee080301436006
  | 6, 0, 15 => 0x90215e05000f9824060284402006078200c0500801824080c05c003e64c820800500801824190300400236041b40a01000b18eeab0301402926090640c055700182408031cc08006090200c86002b58661219004002761984810a5000f9824080301558006090203e32008ed80c051a80472276
  | 6, 1, 0 => 0x9018723e1189d824080301000906598200c05000f98240803010849060c0140200138b18240859014003e6060640c05008e5824050500472276090200cb1008018420602804001d6091780c05008e5812080301402006580200c050080190a0803080021d60901416001f1358248e03014723e6
  | 6, 1, 1 => 0x108200c001f08d824080301506006090180a421109d824065b82c02006092880c010008d96c0803014003e6090200c130211182406028108a276090203e014908d82408030c0003e6091480c2000801824081488002766090200ab500135824081208002516090200c001f2d181006020d420426
  | 6, 1, 2 => 0x90640c053f8018248003040020063b8203e0500a4982406028040094609020080a08109824080f814086060902030051c94d81006028006c3e6090643017008018a81c02804004d6090203005008e5824080f91802006040600a001f0b1824085c01402006090640c05020e58ee081481402006
  | 6, 1, 3 => 0x90200c05409fd898210301402396040d4141000801824370f81402006040180a041a9118240803014a67e6090200c9d02109818060280400276040580a011c8b18107d02804002c6040180a001f2e982408032e4020060302c0200118b18240602804b0396090640c1000801824080323c02396
  | 6, 1, 4 => 0x40146a010020982403040152e006030146a0b000f980c051c8f84e2c6090180a011daf98a8080312000236090200c13000f9824085e814003e6092f00c05008018181802804002760902048170080182408148142a006090642c0500801824081005802516090200a0421209824081900400bb6
  | 6, 1, 5 => 0x90200c0100305824080301400c06090203032008018102402804002c60902030055f80182408031cc02396040600200118b18ee120c8180a046090200c05008698a81c0301408006090200c8f240018240803254003e6090203017020058a8120282c14006598200c0557001824080280524a06
  | 6, 1, 6 => 0x92880c0502109824471e01402006090201410008e58100618004002c60c8180a350080180c011c88c4e2c6618840c0500801824061d00400276090dc3e0500981810061a84002396090200c011ca41824080c0158400604018020011ae9932060280400276158380c0500801818190301402006
  | 6, 1, 7 => 0x90200cb9000f98661204014d8006090200c01002418240803014001a6090200c050d1098a81c0301402396090200c056200181e0e0301402006090200c050089982408030156a396040182001002e98ee083a014022f6092380c010008d824080304084226090200c9d008e5824080301020456
  | 6, 1, 8 => 0x24080301484226090200c0502115824080301434226090200c05228898662e019300200600048100602899424086281402006090200c054094d8240803014fe7e6090200c0500099824080301484266090200c05000f980012040180a1a5090380c0500a2d82408030148a266
  | 7, 0, 0 => 0x401994200280400e00090180a04059098a812040180a04213b24240803014020070932010060280400e4c040184001000b1c24080c0180a011cbb1c24080301402007170480c05008e44ee12040610e0500801c240803004fe0011b8480608030141a007090180a04009084ee12040180a0100241c24080301402006338480c170080084277
  | 7, 0, 1 => 0x90200c200b80400ed3090200c0500a49c24030c8180a0100384810066901402007689dc10060280472e12040190e20000f9c24080301402d0003848101f030c802397090203e050080142e080301502011c8b1c24080333c0a010038481005000f8fc4d709338101f0280400e12043340c0502001c240803005980011b84810060280472cb7
  | 7, 0, 2 => 0x9130100600a1800e120311c0a0400801c245a03014023913b848105a0f814b200709021ae060280400ed6090200c0502109c240803004009211b849860803014003e70935410064e80400e12040180a01228e5c100602804001d1639e4240803014003e7090180a01002804ee0c090200c0502001c1812040180a0421384898080300400d47
  | 7, 0, 3 => 0x401802001c88c58edc3b8200c0500801c5c12040180a391f38cc24030401402397090200c05020007ce12040180a04210f9c24066d8141601003849b40803014020070913010200b00400e0017048101600801824080305c00421f38491006028059800709021b205008009ae00060200c050080183e06028040027163848100602b6002007
  | 7, 0, 4 => 0x171dc100602804ece12040180a0400181c42082d0180a0100395024e203014020070421c0a010013458e1204019c201002b5c244c04080020026b84810060280400e07000180a011c89c58c1204019be05000f9c2408033780a0100384810060280400dd70004810060980400c00090200c05360018ee1202804004d13b84806080f814003e7
  | 7, 0, 5 => 0x3b8200c050080124e54090200c0574001c24080301402e70038203e06028007c2c7090200c0500801cce12470180a01000f9c24082d0180a391f38480c0505804003970939410060280400ee4090200a0100135c2408030c8025900384810061900400397090200c206c80472e12718180a001f09dc24080301408013fb8481006028007ca07
  | 7, 0, 6 => 0x440200c05000f858e00198700c05008018240800800722326b8001006028e47c2c6090180a010009d1ae77090200a001f135c0c050080084271638200c051a804003e77504810060280472e5409020920500801c24030707c0a0100380018080c01402006171dc38060280400e12040180a011cba5c0012040180a0421304806060280400e97
  | 7, 0, 7 => 0x901802001f08c4ee0009014160a008018240803015d0001f395024080282802007040180a04008e458e087187c0a01000b1c002b040180a01003048100602804aa3970902028050080088e12040180a04003adc24520321c0a01003848105a0301020007090200c010008846e000901402392689d824080301020011cb84810e30280400a07
  | 7, 0, 8 => 0x2a1dc0c05008004ee080301400421f0b1c100670814003e163b58241c0301402007090219a06000f846e12040180a010014dca81204018003e11b83010e30301402007090200c810080046e12040180a01229f9c240643814023913b820b40602810002c7092201006028e4a6e126a8200c05000f9c66120c8180a010039dc10060280400ec7
  | 7, 0, 9 => 0x6984810060080046e120301016010008dc24f004018020011b8cc24080f814003e7090700c05008007ce1204019b60543001dde12040180a010038480a01001089a2770903810061900400e1204019dc0500801c00120c8180a001f335824080282802007090200c05000f9dae00090203005020018002104014020026b00024080c01408426
  | 7, 0, 10 => 0x90640c050200484e21040190e0500801c240803014843929bbcc240e0301402007090203e050080076e120c8182e0100109c240803014020079397424060280400277260200c05008e458e12400180a0400801c24080301402421cb848100670814023970900c10060b80400e12040180a0178801c064c03014020016384810060280400567
  | 7, 0, 11 => 0x90200c0500801eced3090200c054b801c1005020d4140100384810060280400f57688481005008e49ae6b090200c010008dc2488780180a0100384810e30301408427040180a016600058e12040183c01000edc10060280400ad163b4424190301402007090203e700280400e1204019e80500801c00120421c2c0100304832060281002007
  | 7, 0, 12 => 0x170489808030007ce12040600a01210e5df612040180a010038013208030140200609021f406028007ce12380180a011c89dc5c0803014024800384898190301402007108200c05008017ce12440380a0100135c244c041f40a01003848101f032e402007090200c05008007ae12040180a01003e5c24080301402007c3bdc24080301402007
  | 7, 0, 13 => 0x90200c0500801fce12043f40c05008e5c00120305c020013b048100500b30004d70438c0c051a80400e12040180a04408e5c24fc070180a010038cc2408030152e007171ac1006028007ce12040180a001f195c6612019300a01003848105a0f81402607040190e050200058e12040190e052a801c24080c014025900384810180280400397
  | 7, 0, 14 => 0x90200c0500800fce12040180a01211f9c24080301402008238300c050080084277092880c050200400e2e091301c0600801e0612040180a01003848107003014723e70940810060280472e12808180a01003fdcc8080321c0a0100384a000803014020077204810060281000e12040180a00220f9c24030407c020011b8b810060280400ff7
  | 7, 0, 15 => 0x60200c200280400e12044200c1700801c240602804005113b8481c0602804004470903810180280400e120441c0c0500801c240843814080026b8480c053f8007c2770407c0c010008c58e12018219a05000f9c240803014020083384a0a08030140239709020b406008e446e1204018200100089c24080300400235039dc2408030c802007
  | 7, 1, 0 => 0x90200c05008008ae120301408002109dc0012040180a04303048101f0280400bb7043340c05000f858e12044280c05008e5dac12040180a0117b849e00803014fe0070907c0c050580400e120401a120500801c0012040188c010030b8ee0803014023970301402001f09c58e120e38c0c0500801da612018200a010038481005008009aec7
  | 7, 1, 1 => 0x90200c05008e61ef0e090200c0500801c0077040180a014930002406080040027603014080b0080058ef0040180a01000b1c240803014003e86b848100602802183e70913010067080400e00090180a0b008e5800120401864011cb0481006028008a5370935410060080046e120301402392989dc240803014030b1cb84810061800400227
  | 7, 1, 2 => 0x9021c606708007ce12040180a011c8f9ca81204014003e26b84811130301402007090200c050080224f11090200c05008e5c248804004002326b84810fd032dc02007090200c055f80084e1204018400502109c000f040180a01003048100600800468d70004832060080046c0009020b4052c80182510040180a0100380024060280400576
  | 7, 1, 3 => 0x90200c040800484ec3040180a01000b1c24080301402601cb8200c8710004002c709014080b008009ae00090200c10000f98ee120e0180a001f3848100602804008b7090203005008008ae12440380c0502001c24060282c020021384832060280400447090200c051c94c7ce12041000c0500801c2419040600a0100384810061900400427
  | 7, 1, 4 => 0x481016028007cc12040180b1700801c2408438802c010038481006438140851709220100602800a6e030407c0a01000b1c00120407c0a011db0480c05008008a5870004810060280472d16108200c0500801e2a12044500a0100384810064380400d47090200c050233000e5d090200c010008dc2408030150200113820b406028106a007
  | 7, 1, 5 => 0x4810180280472c12041a40c0500801c250204018640100384810060280084537090200c05001d87ce12041c00c011c88dc240803014020021384810160281002007090200c300200400e12811300c0500801dc6060280400271638200c0500801402c700048100602a0c00c120401802002208dc240803014023975b83032060280400427
  | 7, 1, 6 => 0x6a8200c050080058e120c9680c0500801d08080f8180a01003848100602920003e7040180a017400058f1b060200c0500801c24080301402008d384832060281000427090219a065280400e12018200c0502109c00120301402004a30cc2406028007c277090200c050080232f18090200c1700801c2488040600a010038481c0803014723e7
  | 7, 1, 7 => 0x902030170280400e12040180b1e00801c240602810003e13b8b824080300400e97090200c050200488e00060180a010009d824080301408421138002408032e4020060902030050080084e2e09020520500801c247003014020013b84810e30f88002007090200c051c8f8fce12040180a0100475c1006438140835003c70240803014003e7
  | 7, 1, 8 => 0x480c05021084ec12040180a010e8e5dc812040180a011cbb5824060282c02007090200c05228e47ce12041c00c05000f9c24d504014020026b848100500ba0004d7090180a0100108b0e12040180a010047dc0012070180a01223048100667814003e73b8480c05008e44ef15090180a010009dc10060281002005d384810060281102007
  | 7, 1, 9 => 0x900c1006000f846e120401a460500801c240602804005313b848100602c88020070301408350580400e120301402001789dc1006028040065163848100602a0c001d7090200c05021fc7ce12040180a0100485c5c1204019c201003c54240803014003e70907c0c05008e44ee12900200c0500801cee120e018020011b84810060280400987
  | 7, 1, 10 => 0x90200c050014c7ce12040180a01000f9c242d040180a01003800248e03014003e68884810060280400e2e040180a012a801c24200b014020013b8480cdb2381402007090180a01210e44ee12040500c0500801c1070030140239163b44240e03014003e7090200c0500ad400e120401a480500801cf212040180a0400384810240280400517
  | 7, 1, 11 => 0x90203005008007ce12040600a0100141c240810014003e26b8002406000f846276092201c060280472e0c09020300500801c24080301400391f3848100602908723e7090200ce1028e47ce00060640c050080181c080301402003e384811250308002007090200c050d80400e330901802001189dc24082d0180a041cb8481c080300472237
  | 7, 1, 12 => 0x94a410060280400e120c0180a010009dc2408030040042483848100602806500079384810060280400e120301402003f09dc24080321c2e0100384810060280598397090200c05008024ce120438c0a012c801c24082d0180a7f003848100602040004271584810060280400e120301002001189dc240803014027f1cb84910f003014003e7
  | 7, 1, 13 => 0x90200c05408e4a6e12040180a81008e5cee12040180ab50038481006028008a3e7090180a011c8f84ee12041680c0500089c2408030140239113cac24080301402397090200c0540804a6ed1090380c010008dc240803014027f3f3848101803014003e7090180a01001144ee12040180a001f1f9c2408034a80a011cb8481006029087c7e7
  | 7, 1, 14 => 0x41680c051a80400e12040180a013f801cee120c8180a010038cc2408028057e007090200c05001087ce12040180a04008e5cf212040180a011cb800240803014723e6090200c0502004a6e12040a40c0500801c24080301020001f38180a04008004e2c709020fa060280400e12030800a0b00801c0006028007c27163049f80803015d0007
  | 7, 1, 15 => 0x90200c053f800fce12040180a8100801c2408030150201213848110a03014003e7090200c050080044e12040180a0121089e5612040180a0100384810060281002457094280c05008004ee00030040023138b1824a40301402005f384810e303014723e768849e0060280400e00090200c0100241824080c018020011b84810cd03294003e7
  | 7, 2, 0 => 0x481006029fcfcc12040180a04001f9dc812040180a001f3848100602a04723e7090200c0500cb400e12040180a391f089c240803014fe3e3f3848112c0301402007090200c053f80084e12040180a04210e5c240803014080100384810060281002427090200c053f8e47ce00090200c05000f98240602800723e13b848100602a0400537
  | 7, 2, 1 => 0x12040180a011c9f9c0012040180a4211300024080301408456090200c05009fc44e12040180a81000f9c240803014003e11384810060280472537090200c050200084e12040180a7f000f9c24080301408391f384810060280084227090200c05020008ae12040180a0421115c24087d0180a0100380024080301502536
  | 8, 0, 0 => 0x344240803014003e700048100602810003e709020300602804004283b848101f03014020082a048100602804002f80000018080301402006000481006028057e0070004810700301402007198481006028100200800048100602804003b700150240803014080070004810060280400ff7000cc240803014003e700048105a0f81402007000480c050200400277001ac240803014003e7
  | 8, 0, 1 => 0x6e0b82408030140200809220101f03014020083b848100602804004280900c1006028040065800344240e0301402007000480608030040023700000240803014084260930c98080301402008094081c0803014020082a048100602804003986884810060281002008090200c0500800844583b849100803014020081984898080301402008001dc240803014023970045424080301402007
  | 8, 0, 2 => 0x2406008004627609220100602804004280004810200b014020070004810060280400bb700048100602804003970004810060280484397000481006028050c00797048100602804003980935410060281002008000481006028040053700048980e03014020070004810066d81402007000200c2002804002c700048100602804002f70004910080301402397090200c0500800723e8
  | 8, 0, 3 => 0x2a048101f03014020080004810180301402007090224a5a030140200800048100602804007e709021c6060280400398090200c870280400ad80034424080300400237978481c08030140200809021fa1f0301402008090200c05008007c7e8000002408030007c236000cc2408030040023709038100602804003e82e8cc2408030140200809130100602805d000800048102002804004d7
  | 8, 0, 4 => 0x68848105a0301402008090200c200280400d480004810060204002007004b82408030140239709020b4060281002008003a82408030140200700048105a03014003e709220100602804003e800048100602804723e7000000c05008004e2c60900c10064381402008000cc240304014020070903810e303014020082a0491008030140200800048b40602804002770004810060280400457
  | 8, 0, 5 => 0x6b150240803014020082e848105a030140200809021c606028040042800048101802804004270004810e303014023973c848100643814020080004810060280400427000481006708140200709130105a0301402008000480c870280400277090200c200280400398090200c20028050c0080000024080301402396090200c0500800843e8090200ce102804003e80900c100602804003b8
  | 8, 0, 6 => 0x945898080301402008000481c0803014003e709021c60602804003e83b84806080301402008198481c0803014020080004810060280400eb7090200c05020040039800048100602800723e700048100602804003e7090203e061001402008000480c05008007227700048110a0301402007090200c054080400398000b8ee08030140200700048105a03004002370900c10060280400398
  | 8, 0, 7 => 0x900c100602804003e800048100602804fe007090200c05020040042800048100602800843e7090200c05009fc003e80004810060281002397000481c08030040023700000240803014723e6000480c0500800842770000024060280472276003902408030140200700048100602a04023970900c100602804004280004806080301402397000481006028007c7e70903810060281002008
  | 8, 0, 8 => 0x90200c050200400228090200c05008008439800048100602804725370004810060281000427000481006029fc003e76884810e30301402008090200c05008007253809220105a030140200800048100602810020070004810060281002427001e42408030140200700000240803014003e6090200c0502004003e800048100602a0402007000480c05008007c2770004810060280400227
  | 9, 0, 0 => 0x90200c050200400e00090200c05000f98001203014020013b0480608030140200709021c6060280400e00090200c0500801824080301402001f3848100602804004270922010060280400e00090200c05008e58240e040180a0100384810060280400397
  | 10, 0, 0 => 0x24080301402006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff6efb77c4b9f0fd07e83f04ccd3c69e39c2ffffffffffffffff27ffff0cffffff9f39d2aabbb5ddada1554cda66d6ff
  | 0, 1 => 0xfffffb77d61cff6effffd6ffffffb7ffffadfffff95584b1ff2227ffc008f0fd07e83f04ff6ef95584b1ff2227ffc008
  | 0, 2 => 0xccdbd6debde3d0dd06e83f04ffffffdfbdf3f5fd97eeffaddddbd6fefdebfffff9110010ff2ab7ffc4a9ccd3c69e39c2
  | 0, 3 => 0xf5fddfeeffffdddfc6feffce5540c266d0caff222377c008fffffffdbfb50008904484a1ff2ab7ffc4a9f0fd97ecbfa5
  | 0, 4 => 0xddd8003ff7fff76fbb7b5efff769110010f4fdd7eebfe7332c3961c63d000000000000ff6ef9110010dddfdefeffff
  | 0, 5 => 0x554cd84484b1ffffff9f39d2fff3e7f93900000006eeffeffffffb77c4b9d5dddeee3fd6f5fddfee3fd600d548003b56
  | 0, 6 => 0xff6eb7ffd6adfff769110010fffff9110010ccdbd6debde3fffffff93f14c4d1c68e39c2fffff95584b1ccd3c69e39c2
  | 0, 7 => 0xf02f817c0fb55444a22525e5548d266d4ebf0fd07e83f04554c0266d60cccd3c69e39c2aab325992900332c3961c63d
  | 0, 8 => 0xff2227ffc008dddfdefe3fd6fff76fbb7b5e55089266c4a90a022011c0290008904484a1ccd3469a3942f0fd07e83f04
  | 0, 9 => 0x6aa7b4eff2227ffe9080f02f817c0fbfff3e7fff9cadddf06feff0c55444a22525ef0fd07e83f04aabbb15584a1
  | 0, 10 => 0xddd80016f755444eaa7b5eaabbb5d92d00fffffdddadb1aab325992900ff6af7ffd4eb4448d24694e30f026813405a
  | 0, 11 => 0xffffffffffffff2227ffc008fffffffdbfb5fffff911291000ddd8001256faffb7fdbfa5a0b995ccada1ff2227bb4008
  | 0, 12 => 0xaaf76d993b56ffff279f39000000d80000f3fffffb5794f3fffff9558090aab3b59929a1aabbb5ddada1504c926496a5
  | 0, 13 => 0xff2227ffc008f0fd07e8bf25d0d506a83b04aabbb5ddada1fffffb33525e55444a201214f2fd27e93f04f0fd17e83f25
  | 0, 14 => 0xfffffb77d6ff554cda0610d2554cc266d6cef5fddfecbfb5dcdfd6febfe7aabbb5ddada1ff2227ffc008faff27f93f04
  | 0, 15 => 0x554cda66d6ff55444a22525ef5fdc7eeffce000006eed6ef55444a021052dddfdedebdf3ffffffdfbdf3ff6669110010
  | 1, 0 => 0xeefbf7dfbde3889b94dcada1fffffb77d0dafffff9110010fffbf7fffdeb0f02f817c0fbaabbb5ddada1ff2227ffc008
  | 1, 1 => 0xccd3c69e39c2ff222333400800000222524e544cd26696e7554cda66d0da000408000214fffffb7596b5ffbbb7ffeda9
  | 1, 2 => 0xaabbb5ddada1fffffb33521cccd3c69e39c200ddd8003ff755444a66d25e554cda601614aabf3d992f3533242921421c
  | 1, 3 => 0xbbb72db96b1cfffff9110010ccd3c69e39c222202121420c554cda4694f3aab3fd9929f3fffff9110010554cda66c4b9
  | 1, 4 => 0xf02f817c0fb0d02c81640dac4d1468a3942ffb327ffe908009100003b46ff2227ffc00805004802405a0a0220110000
  | 1, 5 => 0xf0f507e83b04aabbb5ddada111040820421c554c4a66d65eff6effffd61cccdbc6debdc2fffffb7796f7ccd3c69e39c2
  | 1, 6 => 0xccd3c69e39c2fffffb33505aaabbb5ddada1312c1960c63dfffff9110010d0dd06e83f04ccd3c69e39c2fffff9110010
  | 1, 7 => 0xaabb25ddad00009100002900d0d506a83b04ff6effffd6bd00000006c0eb000006eeffefced3e69f39c2f5fd4fea3f56
  | 1, 8 => 0xffffffbf7bde000000000000f5fddfeeffdefffff7ffffefffffe7ffffceaabbb59d2980332c3961c63d55444a22525e
  | 1, 9 => 0xddd7cebe7bdeffffb7ffffadf5fd4fea7f5eaa2ab5dd84a1aab325992900fffff9110010fffffdddadb1ffbbb7ffe988
  | 1, 10 => 0xf1fd0fe87f1cffffffffffffffffffffffff222021010000ffffffffffffccd3c69e39c2ffffffffc018aabbb5dda980
  | 1, 11 => 0xdddfdefeffffeefbf7d93d00000000408421ffffffff3fd6ffffffffffffff6effffd6ffeef3e79f39c2aabbb5dfedeb
  | 1, 12 => 0xaabb25d92d00aab325992900ffff2377d60cffffffffedb9fcffc7fe3fc6ff6effffc4b9ddd7cebe7bdeaab327bb7b4e
  | 1, 13 => 0xffffffffffffeef3e79f39c255404222504a00000060c62d004448001256ffffffffff1c000c18000635aab3a5dda980
  | 1, 14 => 0xffffffffbff70000000000e355444a22525eee6af7df94e3fffffffff9daaab325f9ef2d554cda66d6ffff666fffd25e
  | 1, 15 => 0x4882900aab325992900fffffffffffffffbf7fffdebfffffffffffffdffcffe7fde00000222524e554c5a22567f
  | 2, 0 => 0xf5b997eeeda9554cda22525effb327ffe908000800448400ffffffffc4b9ffffffffffffff2227ffe908ff2227ffc62d
  | 2, 1 => 0xaab325992900ffffffffffde55444a22525e5544ca2652deaab3a59d2980fdffdffeffffeefbf7dfbde3fcffd7febfe7
  | 2, 2 => 0xfffffff93f14fffffffffffffffffffffffff0fd07e83f04f0fd4fe83f56000000000000fffffff93f14ffbbb7ffc4a9
  | 2, 3 => 0x2900aabbb5ddada100000002404afffffffb7f5efffffffdbfb50a0220110000000000001246ffffffdfbdf3
  | 2, 4 => 0xffffffbb7b5e55440222520cfefff7ffbfe7ccd3de9e39f3e4f9d7cebde3ffffffffffff0000d80000f3ffbbb7ffeda9
  | 2, 5 => 0xffffffffd6fffffffd992910aabbb5dd84a1ffffffffffffffffffffe918eefbf7dfbde3fffbf7fffdeb554cda66d6ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0000000000f0fc07e03e00ccc3c61e31c0003bb1dd8dbffffc07fffe00ffc006003000003bb1dd8da000000000001f
  | 0, 1 => 0xfffff8000000ff0007ffc01f003bb1dd8da0fffff8000000000001dd8000003801c00c00ff0000000000ff0007ffc000
  | 0, 2 => 0xccc3c61e31c0c0c006003000003bb1dd8da0f0fc07e03e00ccc3c61e31c0fffff8000000000001dd80000003801c0180
  | 0, 3 => 0xf0fc07e03e1fccc3c61e31c0000000000000ff0000000000003bb1dd8da0ffc44e227240ff0007ffc000f0fc07e03e00
  | 0, 4 => 0xfff8003fff003bb1dd8dbf003bb0000000f0fc07e03e00333c39e1ce3fffc44e227240ff0000000000ccc3c61e31df
  | 0, 5 => 0xfffffe1e31c0ffc3c7e03000000007fffffffffff8000000c0c006003000f0fc07e03e0000fff8003fff
  | 0, 6 => 0xff0007ffc000fffff8000000003bb00000000003801c0180ffffffe03e00c0c006003000fffffe227240ffc7ce3e73c0
  | 0, 7 => 0xf03c01fc1dfffc44e22725f000000000000c0f807c03c00000000000000ccc3c6003000ffffffffffe0303c31e18e3f
  | 0, 8 => 0xcc0007df8000ccc3c61e31c0ffffffffffff0000000000000f03f81fc1ff000000000000ccc3c61e31c0fffc4fe27e40
  | 0, 9 => 0x7ffffffff0007ffcda00f03f81fc1ffffc3c7fff1c0ccc0061e3000ffc44e20321ff0fc01c00c00003bb0000000
  | 0, 10 => 0xfff800001fffc44fffffff003bb1c00c00fffff9dd8da0003bb1dd8da0ff0007ffc0000000000000000f03f81fc1ff
  | 0, 11 => 0x381dd819fffc44ffff240fffffffdbfa0fffff8003fe000fff800325ff0ffb7fdbfa0003801c00c00ff0007ffc000
  | 0, 12 => 0xfffffffffffffffc061e30000003f80001fffffff8000000fffff8000000003bb1dd8da0003fb9dd8fa0000000000000
  | 0, 13 => 0xff00061e0000f0fc07e1be20f0c406203200003801dd8c00fffffe22725fffc44e203200f3fc3fe1fe20f0fc37e03e20
  | 0, 14 => 0xfffff800001f000000000000000000000000f0fc07e03e00ccc3c61e31c0003bb1dc0d80ff0007ffc1e0ffffffffffe0
  | 0, 15 => 0xffc44e22725f00000000001ff0fc07e03e00000007ffc01fffc44e023040ccc3c61e31c0ffffffdfbde0ffc448000000
  | 1, 0 => 0xccfbf7dfbde00003801c0180fffff8000000fffc00000000003bb1dd8da00003b01d81bfffffffffffe0f00007fd8000
  | 1, 1 => 0xccc3c01c0180ff000622400000000622725f000000000000000000000000ffc44e22725ffffff8000000ff3bb7ffcda0
  | 1, 2 => 0x3bb1c00c00fffffe227200ccc0061e3000003bb0000dbf00000000001f000000000000ffffffffffff333c39e1ce3f
  | 1, 3 => 0xffffffffffffff3bb0000000cc03861e0180333c39e1ce3f000000000000fffffffffffffffffe227240000000000000
  | 1, 4 => 0xf03f81d81bf0f03c81e41dfccc046023040ffffffffffe000fff8003fffff0001dd80000f004802405f0f03f81fc1e0
  | 1, 5 => 0xf0c407e03200000381dd818033040820421fffc44e22725fff0007ffc000ccc3c61e31c0fffff8000000cfc3ce1e71c0
  | 1, 6 => 0xc0c3861c3180fffffe227040003bb01c0180303c01e00e1fffc3c0000000f0c406203200ccc3fe1e31e0fffff8024040
  | 1, 7 => 0x3801dd8c0000fff8003fe0c0c006003000ff0007ffc0000000001fc1ff000001dd8dbfcfc3fe1ff1e0fffc4fe23e40
  | 1, 8 => 0xfffffe3e73df330408204200f0fc07e03e00003bb1dd8da0ffffc7ffffc0003bb01c0180333c01e1ce1ffffc7e227e7f
  | 1, 9 => 0xccc3c61e31dfffffb7ffffa0fffc4fe27e5f000001dd8000fffc07fffe00ccfbf0000000ffffffffffe0ff3bb7ffc180
  | 1, 10 => 0xf3fc0fe07e1ffffff9dd8dbfff3bb7ffcdbf333c39e1ce20ffffffe03e1fccc3c7ffffe0ffffffffc000003bb1dd8180
  | 1, 11 => 0xffc7ce3e73dfccfbf7c03c00000001c18c20fffffffe3fc0ccfbf7dfbdffffc44ffff25fffffffffffe0003bb1dfcdff
  | 1, 12 => 0x3bb1dd8da0ffffffe03e00fffc00000000ffffffffcda0fcffc7fe3fc0ff0007ffc000ffc7ce3e73dfffffffffffff
  | 1, 13 => 0xfffffffdbfbfccfbf7dfbde0ffc046227040000001e1ce3f00c44800325ffffffffffe00003c38000e3f000381dd8180
  | 1, 14 => 0xffffffffbfe00000000001ffffc44800001fcc0007df8000fffffffff1c0ffffffffffff33040820421fffc44ffff25f
  | 1, 15 => 0x7ffffe0f0ffb7fdbfa0f0ffb7fdbfbffffbf7fffde0fffffffffe1fffffcffe7fdf00000000001ffffc7e227e7f
  | 2, 0 => 0xf03807e00c0000000000001fff3bb7ffcda0000000000000ffffffffc000fffc07fffe1fff0007ffffe0ff0007ffce3f
  | 2, 1 => 0xfffff9dd8da0ffffffffffc0ccc04602305f00000000001f003bb1dd8da0fcffc7fe3fdfccfbf61e31c0fcffc7fe3fc0
  | 2, 2 => 0x3bb1c00c00ffc3c7fff1dffffffe1e31dff0fc06003000f0fc4fe03e5f000001e1ce20ffffffffffe0ff3bb7ffc000
  | 2, 3 => 0x3fe0003bb7ffffe000000002405fffffffe27e5fffffffe03e000003b01d81a000000000325ffffffe1e31c0
  | 2, 4 => 0xffffffffffffffc406227200fcfff7ffbfe0ccc3fe1e31ffc0f807c03c00003bb1c00c1f00000000001fff0387ffc180
  | 2, 5 => 0xffffffffc01fffffffffffe0003bb1dd8000fcfff7ffbfffffffffffffe0ffffffffffe0ffc3c7fff1c00003f80001ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 304 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 304 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 304 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 304 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 11
  | 6 => 378
  | 7 => 668
  | 8 => 182
  | 9 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x98507e3a3a43c1d12b47fec51d41398c18d6daf610e13ec60bbc4d780b77245d0a2f86a3095df66102e69fb9
  | 6, 0 => 0x9be2b3a099f86820979a5d3094b9d5709209a710911ca8d08c7747908c0717608bb56c808b0cfc308aaff130863363e07eddb7707d0354107c34b5d0755bd2e071fc4650705737706f02ef706cc847a063955760638e6fb0617cea10616c2c2060678770605fef205ff187405ce6f1305b373180576c9250541dae104892e2e0446c58203f85dbb03e97c2003d201c103b34bc003ac249f03ac152d035a47ec0349bb5e03207bf202ed76e002d69f1a02c256eb02a35f70027b432e0276619a026aed2802673f7e020eb59001df7fda01d7516501c0212101922d040128feb800bf18a700ae95180090f8640082101f005e1f5e0059885900368080001b13f2
  | 6, 1 => 0x1658ec56162c9eb515a29c41157f2c9b1547b8bb1540104814e990f714887efa1467d74114214cd413e967e413d4f77313c8854913a630fe13a100fa13117ea012a93527128a575d126c23b312332d7c1204e72a11ac3f7d11692337112402e41123dc551122fb1110d24728109911fc108dfb00106af1260fe8ac180fccfb020fb9d6040fb71aff0f87a9eb0f1d400e0ef05e6b0ea5c4310e9fc0db0e8ccaab0e840f160e4eb23d0e3592780df503aa0d6b4d430d1060240cf7765c0cf10bd30cc6305d0c9485630c4514960c1e936e0c1ae3d40c0de3a70be80e590bc500b50b51386f0b1376d70ab1918c0aa1a23b0a34a7db0a29e4d60a2878b309fa4f09
  | 6, 2 => 0x22f7e3bf22cc354022abcb44228b8b782228895122253f4c21f40ce021bc88db216eb1d7212b7811210d258520c2b3562014b8841ff2102c1fde28751fbf3ceb1fba03191f601c511f232a691f0a6a671edeee741ec054711e8569621e6c983a1dffe20f1df000af1ded79891dca59811db7f4151d906ddf1d4bb1b41d4a39ee1cf976941ceba71e1c577aa31ba1ee721b8a33211b87215a1ae554351ae4d3311a9bb37f1a755d051a64cd6319e0fc1619a4c687199d01ba1996d3a01981549a196ca7cb19262a4119089e1e18e357811892feb318662c41185ae160184d2abe1761be5b1719e43016e5a55916d6d09316b5fea7168d0601167b58e816597d23
  | 6, 3 => 0x351634a534e71b0e34bd92e334ab51283421c9a4340b27be33f5467333d88edc33d1ac9033d11c9533bf6f823376b3273333a868332d0163329797ac32008a2930e75161308b8d4b306697643052c5db30109ec32fe8263d2fcdd6402f63aa312f3697e72f2c6ffd2ee271782e9f17e82e8b01f82e852e2f2e15065a2dd6ffb62d8a3db72ca7cc942c1d0b3d2bb146392b4fd7bb2b444d022a968b742a69c81229ec47e229c5e2c329b8653129814ba028ae58f328a847bc283ceb83281db75227ab8edf277c494d275b920526cfb50a26c6f053269def892611a92625f9b92e25007fbe24fc96af24ebf8c5242b90e42402d8e523fc74552315db42230cac74
  | 6, 4 => 0x55e20adb55a88e45557784d6555c98fb546791e153a41bed527b0acd5216040d514d96cf50ffa253504084974fa2bed94e3e364d4ddec60e4b856fb849c80e9649b2c81947a4339c478dd2da4789a6fd474cc98446b0a78c465509954600f82345f62df1456b3530451a7cea44cd347944177c7843aebfc641e3e40041826078417766e340bdac2d40a5b4603f72537e3f5e535a3f25fd303ea54a713e7a4f1b3e51fe3b3dec393f3dac53bd3d7b1e3a3cafee803b1ea32f3a9af20439b9eed639aef38239a6d15b3995fab3393be03b38d5ce7437d1bf1f3747122337110ded37030d0736f111dd367e4ef736476f143628707535b54f50359c0c75352d9055
  | 6, 5 => 0xf640d3e6cf54d149c7c5d55eb03ee8f2ade4d713a46bee4d993b56ad902d5b0c8ce6acb38c0b847c8a34f76c892fa138875d8dfa84fccbd1828ebe067be36d2d7a5d67a27751c4e1732961fb717cf9616ee241d66e02eec26dba02206cdb474a6c3eefa36bf75fd769c9f49669904ec9697721696769982f66dfd5d56677849f6606f815648096516434df2963eedb59631788c06307a40662ba0831620d3d4561a85c2561a2ee25602b50d25ffff2a65f76091d5f16df6a5eff18e95edd89255ea19efc5e96b6c85de7f38a5d08ca275cd31a215c7cf9a75c08387e578b6ea156e01c8955f96368
  | 7, 0 => 0x672c3e8066f5b8a0661f0810630021d05ab6a77058ca52a0573298d056af0ba0567fa510551f2ae0544cdf605406a46050deacb04fa6d9d04d4175504cfcbb00499b2c1047e8d150478012303b6a79003a7a7ad039a82b7036514f10342ee7a02fbbdeb02d3625402d338cd02975820028e4848025a06d302463e470229321f020eb2de01dfe0b301c7bd4b01c0cf2f01be086c01bb2cb6019fb52f019f51af018f91e40183aeef017c7e0e01796131016dcd98016d7b82012f0cd001271ba701189fc60118105d0104396600fe21ef00fda5aa00f26ece00bcc8890084b00c00412c3d003a955e002f482700252651001c45a1001528ba0014ac100010041b
  | 7, 1 => 0xb70e1e80b66943c0b64c0700b5d6d290b56d81a0b2d9dd90b2837460b236e970b0d46330af1588d0ad79ab60acc9fe20a9cd3050a75aa570a5db90d0a5133e10a4a18090a3a77c00a200d4a0a1c88f40a0778440a01adfb09f7460b09d69a7109ca1cde09c81ff709a12a7f0993718c098a34cd097a53e00971ca1b095537f9094b957109313f1d09309eed093090f108bd92c008abb2f6088ec9d5087d456408359101082b9e3d08024c2607f8a01807e605b507cb813407c6446507a1618d07983db6078c5152077bbb35074e33b207493bb1073325e0072330e4071ebcc6070b6e270709636c06e0c14b06dd0edc06d133fa06afa0d90694c2350674bcee
  | 7, 2 => 0x1218d9d311f546a611e861ff11e283cf11c9fc5911b4999e119a20571194d57e1174cb241158bc8d11514c771149f222114241d5113c00b610eed49110987933108d829a108cbea210873aff104dd56b10391595101cf3100fe704c20fcc143d0fb172a50f7d0cdf0f747f2a0f4449ac0f39231c0f250b2c0f232de10f05699e0ef2837c0ed51c0e0ed4fd100eabbbcd0e7b5b730e79731a0e68f5ce0e62c7b30e61175a0e499dbe0e41de8b0e3e77060e0b84730df384db0dcca99c0db8a9780d1a20270d16ec7b0cd6fa8f0cd494d50cd3e9650cac17b70c98ae110c9328990c76b2fc0c7515ce0c4d96010c2d1daa0c1de1fe0c11c00d0bd00f4f0bac8394
  | 7, 3 => 0x1a2448241a0397ba19f1274919ed676819e4b47719d6e25419d3606619b15e6819814002196926bf192783c219264f94191c880718f7b2bb18f4e10a18c367c318bc18ae18b5bd8618828941187627b3185ae160184d71d4181dbe28181b6ec81796be4417919cb61783d36c1769b9701747ce40172babbb170706f51702826616a0d74d1658ec5615cc3d4a158cf50715613a2615554fd0152d86e314c25be714bb851d14b7c4bd14887efa145be6f114445611141f8fdd13eef65413ec0a3313e81e5613b4922613b478a2138eec7e1383ce79135843f7134ffb8f1345c7c512ed65f812e220cf12a5b21f1288b0461255565b1236eff11229b727122391de
  | 7, 4 => 0x225227cd22272e9b222383cc220099e721f40ce021c1edf721c06e8b218a6456216f8e3821677a512161cccc2156469b214d3e852118d8ca2112506520e5768320e3556c20e11eae20dc7ec920d83d9920cb0c8a20ca4b5d20c55f8720b6d8282056771b204e5a732014b8841fd17d591fcef5c61fcadddc1f90ec081f7a48501f2f304f1ee037e11eb906901e85d81f1e8569621e56cbc31e1b2e8b1dc7c5df1d7fe65b1d7550671d40395f1d0f04c81cd264771ca1fc5c1c9476741c92106b1c91f0b51c54452b1c0377111c02e4e51bdc203c1bdb1f341bd07d241bb8628c1b1a2c101af0de741ae777391adb9ef91a939d131a76b50e1a67ed6b1a28899f
  | 7, 5 => 0x2e00a7792dfd8d012dce6a3c2d1399f12cfda1512cf45da32ceb381e2cd48a3e2cc6b4a22c7756c52c60eef42c05dd8b2b93415e2b5964802b55b7142b3852982aff1c0f2ac865b32ac5b9242aa950482a71ab6e2a18d00229bfe79b297cc0d4297400f8293e105d293af780292d555f2920d6ee2885da4d286eb3dd2841347c283f1c4d282e0aca2794709c2730f4cd2726dd472724f3bb26e2372a26804281266d2ce426385dd6262615ab25ce8def25c92d8825c5d19325836aef257d279f2579079a2572009524cb8b5524c4815c24bc32c924aa76dc246f838b242a74e02422aaa323e95a4623bd856b2371f15e2320811e22f2b39022afc1f522804cc5
  | 7, 6 => 0x3ac456db3aa265f23a987e5d3a8e31643a75cc833a6372fa3a12271c39bb472c397c92923924d04338f9f1d038f9c94538d7a3213899b8e13897499a3887ec9c38879a07386dc67538673a98384ed6f038495668384577a03813e9f937f723b836f8386a36936f683668da8b3664453f3620a03035db23933574f688353ffe893535d36d34ea9d8534c730bd3487b4ef3457b9423357f35b33036e7132dfb21b32ba0bc332ac8e81328aacd03217679231bdaf9d318e383a315de65d30ec4ec230e763cc30d3ff15309c69a1302f8f99302a880b300e1c3e2fa0d4092f3d7c162f27ccae2ee6a1a12ed106232ea15e5e2e80ed852e7580902e55d47d2e46958b
  | 7, 7 => 0x4c74d9df4bafb81c4b60c5b44afc9a304a8e4a264a40b0044988577f497e8ab7492e513d4909972048b14f3c4860daab4852601f46f3f1d646cfadf846b099304696f8e6462698db4625c7c74623f110461df00c45bc6e8345b5059c456621344561370c45256a4c451adc7144efaef64488eff6442c5ec64421a80f43f9671443b24b3943a00a7f4389c394437f917b43662798433fa33f42856e2f423f8f0e4197cdb1418491fc40ba3bb3400633023fc6f07c3f96f1e83ef2c9303ee60e733e9204e53e354ada3e2a98cc3e2424c43da22b0c3d4337b83d1bf2473cc6935d3ca49d893c83af333c5fea2a3c5cd0913bd23dc43b9f59253b9f4fa53b6671ed
  | 7, 8 => 0x690ef285686021f66732ab57668c788065f1537665dd7ad364ef0a7e64ca23b364bb1a68645d37e66438425e63aa72a8628562b16245d47962415fa3618f83aa610981d0609ba710602ebcf16013f4555f16df6a5e7bfcba5e6b51f15dff97d05d37922c5d068fe35d03b9ec5cb2738c5b6d297d5b1760205aef23a75a656b815a5fdbb4598f6cca58fc5c9c58612ef156c28bb956ac9100569515865679d04355e7a0d655784b9c550f9dbf54fedf2f54bb1162548cc5b5540efd8e535d66b75359b3fb52b8179651e1ba9751cea8ce51bb968e513f899f50b00b3f503e3f224f7b2b5a4f5b60db4ebdb7684e31041e4da171e74c8d80f44c8b8f134c791765
  | 7, 9 => 0x9061903f8ce6acb38bd60d088b3625d88945ac3a888b0dc68869664f87d4a50f8710921c85fefde184fccbd18428a1a9841b45668236f38f81aaba4d81a91615819c32b2819b4b0881957b3580c510098077f7197f348d087d0c8cbb7cf70da37cd3c63a7aade3e478e4f5a27862d68977cbd18277a285027751c4e1769f1642769ada327600854874ebb28b73b7125c739d6ef271e3fb21715adeae71541dde71347e7f7114f9d670ac39d1704a65906fe1c87b6f696a4a6f508a4a6ef09bc76e2c414c6e09f0ed6cab20916bc738476b78b4ba6b6b65bc6b504f2a6b3017626b2864856ae8dddb6a38ec4f69c1909169904ec96986c1e169527654693e0e7b
  | 7, 10 => 0xfa9321d7f2f55546d37d0310d2a6e32cc11a504dbe16890ebc29ef1dba3e134fb7794bf6b1a60c98b03b1c5fadcd0e94abea86aea9536d8da7c8dcf2a5f1ecc4a4ae868da4234630a3a127179d185a189ce2885c9b4c7f429ab8455a9323bdfe91ecb7d991cac90e9195095290eb9e8f
  | 8, 0 => 0x17a485a0178028051742223f174164871703b38d16c885cc167ebc1d1658ec56161ad83314f312d414c25be7147387c8144456111439cce413a260fd12fd05a512d88d1712a036a6126f593f126ac74e122bc8a911f546a611c9fc59117fcfcb116093e110eee49c10bcd6ce109989db0f970d4b0eb2ba8a0e62c7b30db6ae630db3a33c0d359d660cf6d6570cd29d6b0cc838990bedd9ed0b203b970b15b62809efeca509c8d28f09ab8b68097037230907828d08cb2a3507f0d0240790ca2a07852a5a0769545207540f0806d33f7406940e5505c078cc05a02dba0499b2c10426a5410402104d03e5727602c7e1c6020fff7e019bcd0d01737d88011dc737
  | 8, 1 => 0x4433319842a809fe41cd32dd409e34a43ff9d5ab3fd242ec3f521ef63f1911403ef2c9303e0800243d9f9c853d9cd9ed3d7b1e3a3d0bb5b13cf2ea2c3b8c25f9387f886f375c328c3661bf2535db23933578c84e352b3a5932db8bcc32ba0bc3327c9e7a3069bd2d2f21b87a2dbb214e2d7c3bfb2b5379482ad2a9b42aa950482a5066c5292c0d972547379b249d63ef24923197248349f2242a74e0241a19e72358f6eb22f2b39020bd10b4204508b51feab86f1f96edc61f601c511f28e87e1dbf2e791da0f8bb1d43fbd41c91f0b51c02e4e51a52295d1a3039c419e4b47719b15e681957081119179537189246be180f157b1803566017c2485d17c02815
  | 8, 2 => 0xc753aa54b6c414e4b03b1c5facd99b96a4234630a185d9499b4c7f429a7af97c989ed46794ffe11f911bcb61902d5b0c8875e2ba85a3bc0f7b7c8fb079fc07f677cbd1827663a7c66be3cd786af4746f6aeac5db6ad5427669904ec96952e2d9684ad96a655be55d64bb1a686438425e63d8096f613185056091d2585ebd6c475c6c86d75bf8a09c5a9a33625a0f56b155e7a0d654bb116253d94335526f455b51a2f1b55111b38450ba5f8b5046c4424e31041e4cfebf194be20cd84b43cfa04a93910d49dfd6194749554c455fb1d044efaef6449d41de
  | 9, 0 => 0x4e31041e44efaef61957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x16540244c05b2a020a6034c425013000012a2010146540324c0082a020a6028150091301001226890080008304808002001040000020c1200
  | 6, 0 => 0xc60902001090188040068804402000080620200000000028000e1048080064a124040020006200002020710200000000010000900c404000000610300004601008000a404804002088040200511012000010207100001143048000080a0040000540c120400100071010000000000000a400c404000388120000024051000000e2048040000000005903048d300002128090200002018810004099240400008d1201
  | 6, 1 => 0x12a2010080094104804004080c400000500a200001aa2010100114018810000000000000510c12020018260101000d4404800000a80c400000000000200000000020000001841000000000020025402200000aa601020000000000c0084a1a408004000a204001aa801010000000000c00000000000000000000000000000000006204808006a00c40000520c1201000042090080094104808004a8804080000080101
  | 6, 2 => 0x12a601010001201880400000000020000000000001aa40100800163448040020880402004000a2040022a0310200000000004000000000400255002020012a60101000553008040020014404000088120200004409010000002840c00a608240000028412016ca804898000000000010008a88040200048412010022a01102000d4204804000700c40000000000010008220102000d4104800000000000a0000812200
  | 6, 3 => 0x228209010014001880400000000000000000005000000000000115100800004881c40000000000010020a8090080115200810008000c40800000000040001c2090080080104808008a880400004540220400288609008009410481000000000040001891201000042090080109048800000900c4020000000004002982090096540344c04006a88040000150022040000c0110200140324800002a9804020024481200
  | 6, 4 => 0x8220100800d510081000081024020035041204000000000280006104800000700c40000100412000012a201010014402480400a61024080053009204000240110000054204810008081440800354402000001c03100801402148000000000000000080e2020022a2010080114304808000000420200254402020012a201010011410480000a2182402000384120000004809000010510480400000000000000812201
  | 6, 5 => 0x290609008004010480000468244000042501201000000000080000000010000100c40000454062000012a011010011430480000849924040002802202000000108200002018808000901440400018c02020012a8010000000000004004a80440000254c02020020003100800000000000000000008000000000100000000010000240080982a011a600003500520200102091010000640481000a2202400000080a204
  | 6, 6 => 0xc489020001202880400a62024000025406202000000108080006324800000708240800000000020012a20101000000000100020004400000000000100000000018000e400810006a102402002140e200000142090100000028414000700c40000100122020029003100000d5100810004099240000204c920200000200808000000001000a011a40000021012020001c0310100115234804008a0824000000000004
  | 6, 7 => 0x1a20110080080008808000900c402000280e201002a00310080114104804000008020400008062000012a201010011410480000000000060000000005000100110000002104810002008240000008412010029060900800411008080000000006000000000200000000008014801880800a010a40000510092040012820900800850188000000000006000384020000000030828000e20481000000000040000000005
  | 6, 8 => 0x212809000000620480000001802020025041201001282090100002038810002a980408002440a2010000c01100000d4104804002aa004000000000001000146090100105404810000900440400008412040001c4090000041018800000000000800214812020002c829008014c104800000101c40400350812010012a2010000006204804002a900402000000000100100209000010540480400000000098041441301
  | 6, 9 => 0x8000000000800208804020010440202001aa4010200100008804004a8804020010440201000002008080109038804004a8804040025440201001000310000101400808000120240800038c1202001224090000095300804000000000600104402020029840900800000000080000000004000500a2020020a0110080104414808000301c4000025406202000a860901000120188100002082404000480a204
  | 6, 10 => 0x228209010000000000000000000080051101200002020310080095100810000321240000000000040000c2090000000000000006a80c402000140420100082201010008d048800000100c4020040006204000000000000000000008000000000a00000061000010a40901000d501881000208804000025440200000000108180000100400004081440800254402010022a031008000e32480000a2a124000015500202
  | 6, 11 => 0x60000806201000044090000006038808004a80c4000000000004001220110080000000010000000c20200008062000000405100000400288100007014408000080e20200004409010001203880000000000020000000001002024890080000000000002080c40000028c020000024409008011500880400030804080000000002
  | 7, 0 => 0x308000000018404000000000600000061020000086881001050188040000182202000000a10200000200808011410480000001922020000000004001aa2010080000104400000010220000000811020000005081000000000040000000008000000e1000022a201020000010440400000242080000080100000000000000000100404000000c208000000e10100000000010000a0088080000182202000000e100
  | 7, 1 => 0x308100000000004000000c200000000000200014091008000000000000000042040000002102000000708100000028410000000420400028c12000000020080000004144100000080208000000210200000030820000002840800001822020000000002000140110080000018400004a804408000010d1000000000000000000000080000014200004540620400000030800000010441000000242000003802204
  | 7, 2 => 0x200800000000000c000001c2040000041100000000000000000304400000521a404000000000400024071000000000000000a010a4000000000001000008488000000018410000001c200000000210000014091008000043440400000042000000105100000002088100000048410000018a202000000610000000070800000032440000050044000000000004000140910100095100800000500c4080002802202
  | 7, 3 => 0x908000000008410004a082400000000000000000000000000000000000000242080000002105000000908100000414400000012220000028c5202000240110100000018400000901c40200000021040000080880000850088040000024202000004110000000000018001200880800000000040000006101000000000200000000004000000c2040000002101000000000000000404404000000c2040000012100
  | 7, 4 => 0x8288080000038408000000c200000000000300000000020015121480400000142020000006102000000000200000144400000000c208002544020200000000028000040440000000822020000041102000004088080000014404000012220200000841010000005080000000000040000000004000000000200000030810000e20480000001022080000091101000046090080000000010000000c2060000040102
  | 7, 5 => 0x200000018404000000000000000d11040000001080000910088040000000000000000a101001aa2010100000028400000018a20800000d1102000008488080006104804000910a400000000610000000848800000000000000070144020000002104000140710000012038800000000000400000c510200000000008000000000800000822040004806200000000000000000234408000000c2080000091101
  | 7, 6 => 0x2488080000000010000018a2020000000005000000108200000234408000020220400000061020000001081000140188100000000002001044020400000030800000010440000000000040000040104000008208100000000004000000420200000021020000c409000000004840000000000020000000004000006888000000000000000000000200028062010001c01100800000184100007202402000000e101
  | 7, 7 => 0x428810000e008800000008220200048022020000000000000002344100000182204000000210000000000028000000840000001a2208000000000100024071010000010440400000042080000000000000002008000000244400000021a20800000401010000001080800000000000000192200000000a103001224690100000018410000001420200000021000001403100000120188000000022200003140a204
  | 7, 8 => 0x1403100000004044000000080202000000e1010000000002000000484080000024204000000e10200024011008000000000800001222020000000002000004888080000038408000000c20000000021020000000002000000084100000024202000000a100000000000100000000000000300440200000000010000042880000000484080000004208000000a10100000010800000000840400001222020000000000
  | 7, 9 => 0xe104808000020a200000008510200000030800000000000400000042080002806204001aa201008000004841000070244080045406200000a8011020000e018810000100c40000000d1104000002088000000000014000000a2000005905201000008088080000038400006a88040400000000040022a2010100105404804000000420800450c12020002401100000002144100000180208000000e101
  | 7, 10 => 0x822010100000244410000020020400008c12040000001080000d5100808008a80440200000000050012a201010000002840000000042000000085100001a8209020000003840000070044020043406200000000208000000310408000000c20000000000020000005082000d510081000000042080000000001000008288100000008404004a880408000008110200000828808000000841000000042020000000000
  | 7, 11 => 0x800003144040000082202005110120000000000010000000000400000802040000006100000006088100000300404000900c40200000000020000020080800003444040000000000000010110400000010810009430480400648044000000002104000000908100000000010008280c404000084120000024071008000000000c0000212204000010510200000070800000000001000000000000000012101
  | 7, 12 => 0x822010000006204810000002420400001091040001407101000000184040007080400000000000000000000000000e404808000001a208004140620000000000008000032440400002022080000105101000006088000000310400000001c2080000006100000006208080000000008000000c2020000006104000000000080006008804000000420a00000c01000020a0110200000000008000001c2000000000001
  | 7, 13 => 0x200000000000000000000a000010110200000000028000004840000030804000001901202000008008080000000008000100c4020000000000000000908000000008400000000000800454402020000003080800000184080000102204000000a10100000000010000001840400001a2200000000610200000030820000001840400001222080000000005000000908000000048408000710a4040004802202
  | 7, 14 => 0x1080000000084080000212200004240e2020001c0310200000048408000000000000001001000000009080800002144000000004200000000210400000000008000000840400000000020000101101000000000000000100410000000c208000000a10000000000020000000000400050244040050109200000002088000085018808000100c400000000210400004031008000023440000000802000002806202
  | 7, 15 => 0x3082800003144000000004204000000e102002120310100000214400002a8044080000006100000000000100000000004000000000a00000021010000000002000000000000000000008004140a20200000828808000a104808000000420800000000030008220102000004044040000004202000000a10500014071020000001041000409924000000000000000000308000000000004000001c2040000000002
  | 7, 16 => 0x14201010000000000400000000080000000002001aa0110200000204408002088040400000000040000000002000000284040000004200002448120000000000000000001840400001922040000012100000000308080000100404000000c20200000000020011a03101000000284000000000006000000210100000000008000030441000070044040000100100000000508000000008400000000000800000c0101
  | 7, 17 => 0x80000082200000000210200000010810000232480400000042080025440202000000108000000100400000000c202000000a101000000708100012008810000018220800454402010002a0310080000018400000001c200000000210100000030800000001840800000000080000081102000000108080000410400000000000600000021010001c0310100000204400000700c4000000901201
  | 7, 18 => 0x20080800004044040000000004000388120400000000000000001840400000042040004802204000008288080000000004000100c408000000a10100000800820000000841000000242020000002100000000908080000038410000011a200001044020000000030808000030040800001822000000002102000002008200000000008000500c400002140220400000000000000040441000001002000000002100
  | 7, 19 => 0x308000000018404000500c40400000401010000003082000004044100000014202000004010100000608800000001840400000042020000000001000000308280000048410000010220800000411010000020080000000084040000008208003440a201000008288080000048410000001420a000000e1040000000000000000184040000004204000080620400000000000000001040800000000020000000002
  | 7, 20 => 0x308080000000014000000420a000004110000004201000000000000c000000000a000000000300000828800000040440400000000020000000002000000000280000018404000000c20a0000006101002884090200000234400000100c408000000e102000000000000000008400000000c208000000210200000030820000000840800208804000000002105
  | 8, 0 => 0x708100000038400000000000a00000000000000082880800000000000000000004000010510200000828808000000000c000000000200000c1101000008088000000404410000019220400000c9101000000908100000000000000001c20400000000010000000002000000084100000000002000000610400000000010000000000800001a22040000000001000002088100000000008000020220800000c9100
  | 8, 1 => 0x100000000000000008220000000c910200000408800000000000400000000020000000004000000000080000104404000000c204000000000100000030800000010440400000000040000006100000000000200000214408000000c20200000c510000000000000000001840400000042000000000002000002088100000404400000000c2040000000000000000308080000434404000000c2040000000002
  | 8, 2 => 0x86880000001004100000000004000008510400000000000000030441000000000020000000002000000000080000008410000001420000000c1104000002008000000000000000000000200000000000000000000800003244080000000008000000000400000050810000031440000000000080000000000000000108000000000004000021a200000000000100000000018000010040000000000000000041102
  | 8, 3 => 0x2000000000000000000004000009110100000000010000000840000001022020000000004000000000080000018400000010220400000c110200000000008000024440800001222020000000004000000000200000000004000000000a000001210200000000008000000000800000042040000000000000000000100000000010000020a208000009110200000628820000002840800000000000000002104
  | 8, 4 => 0x14000000000a00000c510000000010800000001840400000000000000002102000008688080000000004000019220800001011000000064881000000000140000000008000000000000000428808000000001000002022020000000001000000108200000214408000000000800000000040000000000800000000000000182200000000000200000030820000031440400000000000000000005
  | 8, 5 => 0x8020000000000050000000000800000000040000000004000004010000000010800000031440400001022000000000004000000000080000000010000000000200000000010000000000800000384080000000000000000210000000000008000010040000000000000000000001
  | 9, 0 => 0x400000000000000000000400000000040000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 5 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 42 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 42 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 399 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 399 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 543 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 543 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 144 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 12 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffffffffffff0000000000000000, 1, 65)] (by decide +kernel) (by decide +kernel) low_63

def target (x : Fin 7 → Bool) : Bool := (22685577646536196946412000885230343511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_95696__k12_aux

theorem PEqualNP.Outside.V_meta_95696__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685577646536196946412000885230343511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685577646536196946412000885230343511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95696__k12_aux.upper, PEqualNP.Outside.V_meta_95696__k12_aux.lower⟩
