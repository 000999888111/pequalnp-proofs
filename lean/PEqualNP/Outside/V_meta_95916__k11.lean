import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95916__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x35f777f575f77ff035f777f575f77ff035f777f575f77ff035f777f575f77ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x575f777f575f777f575f77ff575f77ff575f777f575f777f575f77ff575f77ff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x35f777f575f777f035f777f575f77ff035f777f575f777f035f777f575f77ff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (39, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (39, 35), (43, 35), (39, 37), (53, 37), (39, 38), (43, 41), (43, 42), (58, 42), (60, 44), (47, 45), (61, 45), (47, 46), (62, 46), (53, 49), (58, 50), (55, 51), (59, 51), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [11, 21, 15, 23, 39, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 58, 29, 60, 31, 62, 39, 43, 39, 53, 39, 43, 43, 58, 60, 47, 61, 47, 62, 53, 58, 55, 59, 53, 60, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [3, 5, 7, 7, 7, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 35, 35, 37, 37, 38, 41, 42, 42, 44, 45, 45, 46, 46, 49, 50, 51, 51, 52, 52, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xee12c54db749d50ab03b1c5f69904ec93e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffffaaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccccccccccc5555555555555555
  | 0, 1 => 0xffffffff3333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x43216965432686532167654321665432106
  | 7, 0, 0 => 0x5432166
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x53b8002f5c5d73fabffffffffffd40010fffac47ffd0afaaff17f93e5af5f8ef96f9e5ced7be6dafd3a28c0540000
  | 0, 1 => 0x2bffefa31284192502
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8003ffc0d317819dbfffffff800000fff0007ffc00f00ff07f83e00f0f8e78639e0cec69e65a5d3f2ce87e6240
  | 0, 1 => 0x7ffffff3139619a5a2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (71, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30), (71, 67), (75, 67), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (79, 77), (93, 77), (79, 78), (85, 81), (87, 83), (91, 83), (85, 84), (87, 86), (91, 89), (93, 89), (91, 90), (93, 92), (95, 94)]
def r1sG : List Nat := [11, 21, 15, 23, 71, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 29, 31, 71, 75, 71, 85, 71, 75, 75, 79, 93, 79, 85, 87, 91, 85, 87, 91, 93, 91, 93, 95]
def r2sG : List Nat := [3, 5, 7, 7, 7, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 28, 30, 67, 67, 69, 69, 70, 73, 74, 77, 77, 78, 81, 83, 83, 84, 86, 89, 89, 90, 92, 94]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd08ffd0af93e2f93e5d6f9dd6f9eadaf7adafdfffffffffffffff00010
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc00f83e0f83e0c639cc639ea5a53a5a5d19daf19dbffffff00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (39, 7), (71, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (39, 35), (43, 35), (39, 37), (53, 37), (39, 38), (43, 41), (43, 42), (58, 42), (60, 44), (47, 45), (61, 45), (47, 46), (62, 46), (53, 49), (58, 50), (55, 51), (59, 51), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (71, 67), (75, 67), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (79, 77), (93, 77), (79, 78), (85, 81), (87, 83), (91, 83), (85, 84), (87, 86), (91, 89), (93, 89), (91, 90), (122, 90), (93, 92), (124, 92), (95, 94), (126, 94), (103, 99), (107, 99), (103, 101), (117, 101), (103, 102), (107, 105), (107, 106), (122, 106), (124, 108), (111, 109), (125, 109), (111, 110), (126, 110), (117, 113), (122, 114), (119, 115), (123, 115), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [11, 21, 15, 23, 39, 71, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 58, 29, 60, 31, 62, 39, 43, 39, 53, 39, 43, 43, 58, 60, 47, 61, 47, 62, 53, 58, 55, 59, 53, 60, 55, 62, 58, 60, 59, 61, 71, 75, 71, 85, 71, 75, 75, 79, 93, 79, 85, 87, 91, 85, 87, 91, 93, 91, 122, 93, 124, 95, 126, 103, 107, 103, 117, 103, 107, 107, 122, 124, 111, 125, 111, 126, 117, 122, 119, 123, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [3, 5, 7, 7, 7, 7, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 35, 35, 37, 37, 38, 41, 42, 42, 44, 45, 45, 46, 46, 49, 50, 51, 51, 52, 52, 54, 54, 56, 56, 57, 57, 67, 67, 69, 69, 70, 73, 74, 77, 77, 78, 81, 83, 83, 84, 86, 89, 89, 90, 90, 92, 92, 94, 94, 99, 99, 101, 101, 102, 105, 106, 106, 108, 109, 109, 110, 110, 113, 114, 115, 115, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 15
  | 6 => 224
  | 7 => 1239
  | 8 => 658
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe0ef05f2cdba78edbedac1edab90de9e8b985c438042be1d7498615d71f980a3713a7d044e1513b52abb2d8425dd032c1a5d25cf13621bf203d02109
  | 6, 0 => 0x390308c538970b48388f0bf63706fda135922d8b356f2fe43533bad53463a85832c1de4b321b028930d6b87e306389f430472a5e2fa076e92e69cbf72d9969f12c0753bf2af78a822ad7ab3629ff9d072979e1cc291c497e275e69d9251a9907250952dd236819bc2341dc30230797fd22e82c6a213b02e2202940491f98942d1e0a1dcb1dfe6e961cbb52841c53c4e817f6bf5a15082eb114e1bd5e133958aa113246da100756f10ffc67a40ff1683a0ed9eeea0e052d160cf95e9b0c04c1040b990e970adf0b510a09388a0932615204becb9e04b683f60456440604454b3304406bf804306f1f03eb20ac03bc06f203666d8b02543fa801aae7c30180184c
  | 6, 1 => 0x63687fa762eafb876283c05c61fb67ed61e648eb61cf551061a9ecc8614bc47760c962185fecf35e5f6e35695f44ef795e0cd01e5cee3b8b5cb52d155c8ce8745be667b059dbe12559187ad2591270ca5747c33256d19a2c562a0f6b55eb29d454cd52765420c2d05236bad3520bfa735024ce444ee985ed4e16fde24cea761c4a219f0049f9e62e4995c8b748dbad6d47544bca46ad5d3946959465452c272e439f99a24347f3624340c14e42ce2dd84255d7db4227b8be4163b4a841007f9b3fc1cf3b3fa907253f84f6f93f61bb383f3a0bc53e8ad3da3e0c10933d83c0b43d6d9c853c9cd6d13c54bffa3c3c9f1c3bab4da93b7f28733b456146394e5f45
  | 6, 2 => 0xb2e44c65b2b15729b16aa995aef3395dadf4fb33ad5401d0ab481eeea68daad5a58afd1ea47b56a0a46ff283a451bc4ba3160edfa2c4ce21a0d28c80a09c684b9d9649779d63fec09bb01b319acfab089a0b72249903828b973dd18096492242949769c793729031935ac6bc929e1fdc9208b78190b83a66907e80cf8f2e05058d583da18b5f39ff891e849f8805505487800a9e8757cfd981b8b4607ebb9ab77e3136ec7db5ac4b7d08653c7c7041357ba4855577df355c767f169673675031729fe73571d7cfed7069fe8c70523cb06fa3efbf6d86dc0f6c730d4f6a3bdc5468f671ca674563926602d8fe65dbb605659416d0648596326480bdff63ba699c
  | 6, 3 => 0xffb628f8f89377d6f266a229f0efc1f3efd2a02eebff6ccfeb13330deabf6592e77a93e0e7195d5ee704dad0e5e1a597e1bf758bdde0462ad29269f3cca2f051cbdd043fc9439cb4c8deae07c8be5930c7c2a6b7c4457e07c32473a1bf557c39befb1811be67bfb3bda093c4bce9642fbb8fff3ab8a456dcb4ce409cb3fbe2b2
  | 7, 0 => 0x7f108e407c0552407750b400760e25d072f7f9a071461c2070eb1fd06cbe990067530f506702c4b064302cb0627f6d8060a6a3f06058d0505d6ac5805bbb0bd05af99e505adbcb6059d2746058dcbef057cdf820575064f054958ff053cbe9104efe59204e1b3c904c0743504bc783904ab97a30493437b0484cc9b046150610418bc780411d98303ab2eb50392c5b203804ce3037e4be0037872b2032977ee02f6ee5302e1e2c502dd727602b2851002a8b174025d31940257a05d02543fa8023fd4bb01c1d4af01c0a2e701bc876f01a196cd019b0ddb017b4a050170ae5b016521d601329936012c01f60112bbdd00ef0bbb00ddacaa008c89e70076f404
  | 7, 1 => 0xfbda5f70f9f0bbe0f49b4150edcdef10eb93ba60e977a600e8866b00e4e2f900e150fb00dc19b8b0dbf61cd0d7409ec0d4098cc0d1cb5990d0c48db0cff68d80ce1019a0ccb350e0ca42c5e0c7135af0c51f0e90c50b1400c4eb3f30c483d510c3741000c2ff5d70bfe21200bda75390bc444d70b90d24c0b7efc6a0b7c04c20b5ddb490b530f2b0b48effc0b39e2650b30cb8d0b1d8a170b08189a0af3449f0ae7b09c0ada0c450ad5ce650aa9374f0aa1d2650a6f002f0a69e8c10a43a2c80a35e04f09ec861709925c58098bc15f097f320209380fd40901d23908f275e108ec678308ec05ad08c240fe08b20ca8087a9d140863fbfc0829145a0822b4a3
  | 7, 2 => 0x16d9da4616bd0a59168978ae166030cc1659026b161181aa15ff762c15fdd88f1581d04515568145154cfadb1534b361152fb4ee15101021150a310714f8265414e124ba14a557e0148a79f01488e9ce146ac20b145035bd14445eca141844ef1417974f14094de513f981e613ce7c2713a9910b139e1fea137fd1a6137d790a12e2be6d12c994d312acc89b12942db3127d755212705f9c1268587c125300e01246b2cf123c6cf712373fbc123045c2122f385d1227a3eb12244500122014f911dea18211b81b0611b1fe8611a581a2116dcb7a11662e46115584001132116d1101f55910ffcc9c10b9f68f1092f7cb105286ac102a1e841019c3b4100a20cb
  | 7, 3 => 0x1ec5cdd51ebb6f221ea6debe1ea09f651e2997161dd253aa1dc25b951d9e8e231d85e8be1d803ecd1d3c2d0e1d30b6801cc6a2d91cbc460c1cbb52841c5b8e121c546f011c463f541c2f00e41c1b4f211c1420c01bf5e1041be51b771bda33fb1bd7173a1bcbd4961bc831571b7574581b56186d1b2390681aa5aeb51aa030a61a7c3e521a63583a19f6988819dea58d19b0e46b19a37236198e6699196cb196195f3bea195bc1fb193520121931313f1920239919160c4e190ee44f190cce741903508b19011df918fed03b18e33e6c18a9740018a455ac18485866184374611827dd8517d3959d17a5ba3617a1b08c1777fa021776e90c16f21d4116e17237
  | 7, 4 => 0x25c8aff6258e4f99254d36b0250e7a2c24f4c5d324f154b624d5e58a24ad4d772461f7992460eddc23ffcf1d23f828bc23f4142323e0781323ddaea423daaaca23981680237cdf752347ba41233efb53231151c222ee679722e82c6a22b6e41b22b0844122b048502281c12e22776461221fe48121fdaa3a21fa3f0921cb556f21b0ac8821a30c4a2199a33a219552502192358f215b7f67211c5a1e20f4c86620a3afea20946edb2086e9f0206a9523205b4efb2022f7f5201b7f3d2014f6c61fec59ca1fe298bf1fdd55ed1fc5d5bb1fc12f9d1fadc5b81fa05fb21f84e77c1f6805141f3b29621f295e471f21f6831f1d57121ef55c2e1ed7b4ba1ed5b76d
  | 7, 5 => 0x2cbcab8f2c9f89672c6d3d172c5edd722c4ef6122c44e2fd2c2d5c962c0bc31d2bee31ef2becf9ce2be8b1b12be719652bc41b672bb7946e2bac62152bab9cd32ba14e5f2b8c9e672b41ce8e2b3f02d92aee3e1f2acf5be02a9d14172a994cca2a9103df2a71b0ff2a4e6ff52a4d2dfa2a26d4ee2a1d15ee29f1fcab29e6048129cea10f29baed7229b34711297920bb29689b07292dc61e2920c36128e7344628e556e628e2a5cc28ab0abf28a985ec289b38a4287b3a16286b66a527da2af827b73d8827b71d742798bc5427865dcc276891f82763609f26bde4b62694b2782693d7bd2682ce262650a4c82632174b2631db792606d52025de164a25d2ce66
  | 7, 6 => 0x364414c63641265836276278360fe990357fa902356f2fe4356cfdb3350afef93501054b347febe2347c9b2f3462ce263437b0023416970033a2557d338c7d963374073f3363fb94335a973e32f7a62632cf991732cb631132baa1dc32a63d723299656d328181fc32794d9732699c393263c0e532483317323c3d3d31f8008331e7404631cb1f3231a237ba317a05ff311bb38730e893b33096061d30773b9f3056d59930166e862fe1f3432fa440a72f89bf642edb727b2ecd6d802e66f4ab2e60a8472e50538c2e36586b2d9d91822d7c1e082d725bdd2d64f8e22d58501c2d3c4e342d147ac22d0125432cfff2c22cdddd5a2cd197e92ccb93232cc663a7
  | 7, 7 => 0x3f0ca2f23ef440913eed3ec03e89cc553e5784fc3e4b1ee13e19e1073e17aa953dcec4d33da1925e3d7d44913d6d90453d2edc593d0f72d43cdba6723cafc4243c7aba583c67488a3c669fa13c3901413c1464d73c0edef13bf15eaf3bdd40a63bcb07e53bb564ef3ba96b083b94d43b3b9456193b7af2253b1b967c3b1380523b0067963ac574b73ac20c3b3a68f13b3a542d033a1dec7b39ef9572395d73d239566fbc39529d45394e5f45390fc92638f011fe38e91c8d3859d1e038518fcb3816df633783c7cf3779afd6376dc556375336a0373c43c5373450f1372418d33720881d36fe534f36e9b4de3693124736919fe3367c4482366f70bd3648cb9a
  | 7, 8 => 0x482166ae47b4accf478ebddc47690df2474520284712b007470b1f8f46d83668466083eb4640145346163cbf45ec0c4145c41d5d457ff4004537fad144d5d99844d475f444ceca0b448f6a414488a5b44474265b446036eb44339eb343fff3a7438de50843850a5e4384788b4361a93f435b2a1342c2f6f7428bfec1427382b742684e7d4262d82b42502cdc424d1e51422a4e424224088b420c42fc41dc4ef4416be5424163bf0d413315254131d7c84128b8584121384241007f9b407d2a90406ff8b64062af3140560b374043898640383abf401a2ca23fefa2ee3fea16a73fdd1e233fda6e2d3fc828593fc732ad3f8d0eb13f890dee3f7a90213f335727
  | 7, 9 => 0x5158d78251063bde5105728150b2a3d850aea6fa50ab71a050984c7750145d9c500991ba50068e5d4fd735c54f76e66f4f475a144f3dc68f4f3d98634f0792e54eee4c044ee99bcc4ebea1d94e868bff4e04f6154e03728f4ddfe2b14dc826234da5832d4d993e174d8909a54d77ae3e4cc95ad54cbe08404cafc42b4c81eae24c761c6b4c04ca274bd606374bce8f284b9db92d4b96cca04b738f9b4b5ae9c44b302ba04b004a094acb4e804abd17144a9e4dc54a9105ab4a4e73654a00b35049dd75b749da3a1a4982a83a494d308d494257d649312ce248d1af4748ce69e54896ed0a486c416948649b08485aadf0484f633148471d16483e998a4831d79c
  | 7, 10 => 0x5b71bd755b0829275aa9b1995a98a3c65a7c5bdc5a56edbf5a25d2055a0b99c659f28e5759eaab6659c7dc1a59c73ebe59b50b9859b2f5d3595f39e25948325b593f69f95938fac158cf40725896bb39586e969a586d1739585a78fd583bc26957efe95c57acf5a3579c3eb55786448757815c0957380792565a280c562a0f6b5610ecec560b7c0556089bd155e8acb955c8336055c0ece8559c9bcf557fc6665551201e54930cbc54907275548979ee548141275455dc54544b5ee254357bce542658d05425533753e2c52953bfc4f6538940e05379397452ffcd5b52cd7b6552a82ea95288571852720c6052693dc652313ac051f78f8651cb327951b27c0b
  | 7, 11 => 0x662799f565fba40a65dd194a65a3f96a659416d065899aeb653b971b6524d4b464e7d4c564e4a61b647e4f74645d12ab640b0b216407f08863e67dd563d279b5637b095963794d0763762092635e2fdb6332664b6310e58462d7f9ca62822e5961fde9e961f39bf961a56128617088556145a553612f212e612af0f560d8711c60ad96c6606b45c55ff3424a5feac0205fe8db155fa411fa5f932d325f8d480d5f722f0b5f2e7e875ec008105ebc5bb65eb35c985e2b480b5e2491bb5e1597525e0501665dcc6e765d81b6995d514b225d3e69435d2a089a5d1d49095cb35aa85c81875f5c604bd35c09abb45bf685265bf3cfaa5bcfa0de5b8ca6ef5b73dee6
  | 7, 12 => 0x73f4cb4673dd4e9e73c0b5f773bf77c173a361e8736600f47318b35073044849729db504722f1f99722f1a6071f932857188c43a716e07d670e28eb770c409cc70988420709007b3705d79146ffc1a626fe2454a6fc9fdd06fabdfc36ec311bf6e6448996e304b066e295eb96def1a866db685246d53d52f6d261d496d035f566d02bbed6cf2dada6cda83836cd8ee756c1b2c206ba5a53a6b9b02e76b7def1f6b60f4c16a6ccfd86a61d7f46a2726f56a0edf7b69ed824b69d59c8968e379ff68afb5526880bd9d686eb7e9686d8b4c68562d84683bdcb16810395f67e71fe967c8968e67999f5d676907366760805467607f7d673f4c28668c6516662b3269
  | 7, 13 => 0x7f0b4f9f7ec090487e22c1777e09bf007dfc3e277ddf8e827ddc7ee47dc0c5337d8716b57d6d98b07d6c15fc7d65569f7d5f779a7d4c2e8a7d0a8db37cc6eb497c43909b7c3918fc7c1008897bd4c2487b92d5907b8e61bb7b72c8097b6057077b5ebd547b3f20127a4b421f7a31278c79fd4f8379f6d08479bd926a7911f3f07907e91678c9a32478a11010784437a37827639378273e627821608f7817b83377dab3ce779f059d779110357787a42877322ee876ffd32076e5fd0376d780d676c0d8bd763c3336760a71ff75fe789e75eb62dc75d00e41758401bd7568e66a74c1f5a574b47f2074ad0fdc7477b3817465084274558c93744b2fc67442312e
  | 7, 14 => 0x8c83b5408c4400d88be79df08bc699bc8b9e866e8b85b24d8b7973b78b1ab1fb8b02c9b089b927fc89a4f14a8955c3758953f0368943d5b08916932e88c88d2d887a3a62884a06e78839f47e8822531b87ffda0c87fec4f387e6404787cf0516875bae16873b829a87354825868e905286624d3d865b1826862eae2a8627a000861630e4860231e3856f2fa7856ed5b2856b7e66853763cd852b067c8505c9388496e31e846045eb845849ea84554d61840acbf583e9d2f583d8973a8395fa12838cd2f4832734518323c835831cc39282f4d4ae82af60f182831ddc823ec0d782052d4581fbde8781f99a1680761e0080417eda7f7acd587f27a60e7f17214b
  | 7, 15 => 0x9cf8b8919c542b6c9bfb85349bf03e879b0997579adddd159a5e93519a552cae9a4a440899e8ccdf999fc4e39999bf87995bc4f1993a63059931892e98d1428798825a89982c54e297fc851797ef259f97ad9c0c972a67f696ce4bb0966ea317963ad88e961813fc95ae316295aa87db955ff46d95100f3094b41c9b949f996d949cb6d3945c39669425c31e93c5aa75937441ff92b5d6cb92ac29d2928f73b69250f5f59234694092165aca91560a8891549cab91132d5b90faa97290ef23d690e9361a90e37b618ff1716e8fe67b148fa5c91d8fa3fecd8ee398e88ee33e398e4a8ecf8e40b9f28e27c3208da15e9c8d86bf6a8d83a03d8cd964bb8cb2c294
  | 7, 16 => 0xb096b845b07dc9feb06ad461b0121dedaff01394afe8bc0aafe18784af5c0aa0af489187aeeed067ae1cc239adc0bf04ad89a750ad1cade9ac9d4b7eac69665aac247027ab5100c9aafa63baaa2d9db5aa193f6aa999d69aa920f00ca8de8f5ca89574a1a891ac12a852ecffa77c7965a727a6caa70b66daa69eee82a659c14ca6240787a616b6f5a60f0056a5c41861a51ec3d5a458f83ba44ff26da3f3865ea380803ba2d4b0bba29e7d11a27a91eba2618958a257c8cfa1e8076da17cfcbda15a5326a140f655a13bc272a133486ea0c6a2d0a08deef79fcf6de89f0023059ec982f99ebf4db09eb422719e3dc2b29e0ff80c9da220039d68ba619d199266
  | 7, 17 => 0xc945605bc8fab86ec8d006c4c8b97133c807e7f0c70007e1c6d4cfb4c671ebdfc56630fac55b617cc53766f3c4ff8577c4440d57c3936b41c320d880c30aac5bc2ed5498c17ed651c168ad6cc14a3a8ec10e17abc10b3891c0dc5e0abfc77b96bfac6c37be642babbdbb3942bd9fa6f0bd3adb21bc9c0daabc2492bebb7b86f0bb70eca8bb5378c8bb22517abaf17c84ba3f07ccb9958695b92198a4b8dcf838b898b899b87a1d51b8635686b77e1c96b69361a9b678c9cab610bb74b5f71899b5f18713b5c738d6b53b018cb4d9d4e0b3e0c6e7b393fd6bb36ec44cb3540f91b3421c74b3048b6cb2de4f3db2d7cc3eb2d4fcb7b2a1db38b18643e4b17be717
  | 7, 18 => 0xe9930e60e93fb4ede8cc06c2e7a6c6a4e73c13c8e6036a68e575d4bfe485ba91e3fe676ce3e3e743e3849698e13cfe9de05d5a38e049e7b2e0466f40dfc27458dfa56737df70e45dde6b731addf2f7ddddb07f9ddda7b50cdd93f7e4dc58bf9fdc3e8f5edbc806eddb6756b3dab3df12da4376d3d9ec8cf9d969bdaed85bfd9ed83a4ea8d78b90d3d74b9fccd72631afd68aa76dd6211dd7d57f8f96d45b1f47d4169cedd30e7a80d2dd116ed2a0df49d218fcc4d1a91410d16cd05cd1154594cfb82fdbcf81ad46cf007eb0cefde20dcdd61c36cd679067cd5319d4ccab5ddbcbedf5bbcb3ecd41cb10e67ec9f6ecd5c987c7c4c97cd467c9714e87c94df1b1
  | 7, 19 => 0xffa8eba3ff1cc416fe7af1dffd6bac6bfcef2995fb43ca00fa48f885f9fe96e8f8987c2ef5b61788f57e43cdf4edf005f477ebd1f42bc336f316730df19ff405f18ad609f0efa983ed4b5bdbed47d3f3ecc1455aec189ec0ea10c129
  | 8, 0 => 0xdadfa5a0d3268a60d22c3c10c773f860c5d09e50c54853d0c51f0e90c0d30c80bec28f30b2b37830b0609310ab4a1890ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a39349c0a1fa6d609de22d109d68ccf09bf261d09a77f170985763108f35af2089092cb0833f0810819403207ed17e507db97c8078c2302074f616d072f7f9a06d230d8069910f8068a02260653c13a060b2a7f05dedabf05a2ea15053879fc04dcbd2404d9263804c0635404ab97a30449746d03b7b653039fa6b5030b9f2e02c61e3b02aad2c5029f3d030262d47701dbcf0801bc876f012c9525011ae94c00e490f200e34df100ddf2a300cfb35b00be36b10028e6e600274461
  | 8, 1 => 0x1cb620801c4f9d401c429a3b1b5837d81b3c53961afe2ed51ac0a6871a7c3e521a53f0ab1a23b7671a0a904719cec22119c2c30a19adf713194af0fa191da051190b69dc19056fde18d249fc17cf33421795e89717200d3a168f19c1166637bb15ecdf7b15d5932115bea2f31526407d14e4c63814a557e0145035bd13ed5e2f13e901b913b9b299137f559c13741cbf13172ba712afea60128c14af12859ef0127e084312462f1e1240e4c8120d0f3e12034bf411f56dd811f2fca411c0a85811984aaf10fb98ac10cf47f7101f7d6e100673930fd78a7a0fccaf800fc3b1df0fb337cb0f0eb80d0f06994d0ebc67fb0e6d5e210e6cd5970e249e6c0e0815b5
  | 8, 2 => 0x2db352fc2d85324f2d0125432c54b4db2c07c3d52b7606152aef8e702adb030f2abe246a2a92cbe42a709c152a6313172a4594b82a4383fa2a2fc9032a134ad929fa667029d9da5e29cf964b29cf5f9a29c1469029bd37e2299e18fb298a64c92946da27292cd5a028e43b1e28c93b4a284eb304281f543527b71d742770017726babd8926b675c3263c19f42629e4ba2617efd5258b0893254a64ef25050bbd24ebbc0224ad4d77248a766324582c842406283b237cdf75234f5f792337f35b22a83ace227957f7224ab5592167a449211ed87820d8266620d44a1520d3f0cc209f67772078320420413c611f54e0291ec5cdd51dedaf2f1d4ba48b1cf51ab4
  | 8, 3 => 0x3eaffdf93e95daab3dd5d1c13d6e44253d421e443c32dd5e3c1a0eb13c0edef13b7a38d33b6409d33b1380523ad1ad2e3ac240543ab1dd713a5d6d8d3958a0f3394fb8b438e13390389f56f0379bce513794f8c7378e462f3783c7cf37839df3375cae673758d8c1373450f136c21e2336b8da2f357fa90235758c3a356cfdb3353ad8eb351f28e73517af45345e83af344f0f293415ef4933eafd3e3396ca933320e7c332f7a62632cb6311321af59831e4c1ee31cd2cc2316461b031579351313adfc031339148311d5e6430f8a76830be6335304d10ac302c15b82fb62c572fa0f73f2f2a78582ecb0af82eaf12402e5ad0f42e4d59812e0e189b2dbc729b
  | 8, 4 => 0x4f3dc68f4f0792e54efcab694efaa39d4ef8d9b44eee4c044ea4dd984e37e7e94dc826234d1f0d0a4c976bcf4c75e6344c197ce34beff0934b8bd0864b7de2204b68370a4b4e74fa4a3e12424999d4f8498e80824982a83a493fdda9490a413548f6e8af48dc8e6448812873485f64c64858a7fc47eda46b479eb2bf4747e7a84729fcca4719203d46e797ba46710d20466ebc0145ec0c41455186bb454ab35b44fac76444fa1db344d475f444a1f9124328eb01431145a442cb515e4272782d426ce2424210a9cf41bedf3841af37b4416b83fa41579f7d4129e34b4127055140fbaa5140f5ba4240c7e70740bb737440883beb404bf1993fe11f963f3c6838
  | 8, 5 => 0x615fcb7161586c7561437d3a611f4c955fe8db155faa0f485f78e8c65f42f66a5f0070025ec4e5225e76f40d5e48a0085e46c38d5e10b92b5df314645d9313835d17cb925c99a7b05c4f4d0e5c09abb45b642e405b61707b5af5aeb05ab1743c5a3189ca5a0e8d6458e90c7558d9d41758afec9558804da1586cdc5d5843cc14573356b757071c3856cab362562eb611562090c7560e573b55eec6f455cccda355ca6f1f55b56957555817c954faa4b654e8561754b7c9be549db72453af9a6d53a138d5536d36bc53064a7252ffcd5b52f4ce4052c743405288adbf51e8ca4851800ebb5146eedb4fd860234fd5168d4fb656414f76e66f4f5e5f244f47666b
  | 8, 6 => 0x76f5200b763302ef76104223757c98e9757993917506df3b74b9889f74558c93744b2fc67433b9e773f5bfea73f2d57473d3da2d73c806ee736600f472f0848b7276fc04724cc6ed723112c2722f1a60715d84107159ccc070c409cc70a561d7709f29e0709007b36ffad12e6ff842d26def1a866dc9ac696c7230226c6fb5386c3fb0cc6be59fe46bdfc9916ba28d866aa615616a2af34b69dfb63469a020e968cac957685e33e16822534b67f4ec4c67c3833566a00faf66849277661c891c65dd194a65c4115665a3f96a6589e6d0657e3cb1650d018564fe0ced640b0b2163edca6b63794d0762e4a8246256236e623d59bb61fde9e961aab76f61693307
  | 8, 7 => 0x9222e770916cbbed90bdf75290bb5efa8e6174548da96a018d9ed34a8d8d8c8c8d7d2b808cf9d90f8c32cbff8bd5dd3d8b44b64e8a80765f898adeb08836d17687d44ae6878f7c00878bfb7786ac8cc8869920c385e9baae8552cf1785096e75847d64f584554d6184515c6283f51b858315e72a82912c53826e746480f8674380f84f098099304a80761e008059a252800a23d07f6b56597f4c37c27f07cb617eb1fcf27eb028c67e439ce07e29b6107e29734e7e22c1777df89e587ddf8e827dc0c5337c64cf447bf0e1537be224367be06ce07b6dd1c67b0689127a4a86af79eed83c79bacece796de2c7796cd8a379413ee27885f9ca7761408c775fe21d
  | 8, 8 => 0xac857047ac040c56ab623f55ab5143c1aaab0016aa5b6ceaaa15d0baa920f00ca9167427a8f03e1ea8d2b317a8557bcba77df1eca7325707a68a021da64c4c6fa615137aa5b90342a54897d8a437d960a4050625a32ca2e7a22ad984a1227608a11191f4a025d6c4a01ea369a0191daa9fe86e8d9f7083209efa078e9ea809f79e2240289d7dd3be9d4346a79b0997579af4a6149a6fb1559a1ae87b99f3538199e04af999a889eb9980045f991d9b8b988a940b972a67f6971b78fa971576b396ebd01496bfd52d96215a7395f6170295beaa3695a5e40295152c9b9415222e93ef512a93cd976f93bd736392e93b1e92e0a5cc925af4c59250f5f5924c0e44
  | 8, 9 => 0xe4f1973be474394ae2b1e16edf632782df3041e7dd5f96a2dd19f566dcdb46dbdc0897e0db9cc1d4d9c165f0d8a178c2d87c10cfd744e4e4d7202886d70629ebd2ef6187d18f0176cf7e006acf539ec1cf1dfca2cb9ed109cb2b9d74ca5ab8dac88e04d1c6c4a684c647bb61c56e85b2c4c59ecec401c7bcc35c2706c31a71ffc2838668c23db30dc1c961a3c1718d44c14a3a8ec0eaf36bc058511fbe46a967bdadf2e6bd501a59bcb2b5c1bbec2fc5bb22517abaf17c84ba5dd9a6b94a176eb8df237ab8d96746b8c5c946b87c35b6b4f34ed4b4cd11d0b45a1eb8b1fbc708af8570ebae2e8767ad50cfe1ad3efc7bad2b887fad274163ace009d8ac905a35
  | 8, 10 => 0xff12e046fbb07c3ffa48f885f97d5452f7705476f5d284e5f3f7ad9df110d2ecef8f5aa1ef463ff4ea52f08fe8509b6ce83dbd95e7b46f4be77c9626e5b77519e54a75efe54102c5
  | 9, 0 => 0xfbb07c3ff7e6f7f4e77c9626d292fa8ecd3d5fe9c56e85b2ac905a35aa83b7faa11191f49222e77085e9baae7c19601d7b9511f56aa6156163e0daa35c4f4d0e586cdc5d506e1bf9475dbbe84328eb013dd5d1c13d421e4436c21e2330be63352eaf12402a92cbe4227957f715d5932112859ef012462f1e120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaa00000000ffff0000a0a00000ffff0000a0a00000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff000000000000ffff000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f00000fffff0f0aaaaa0a0fffff0f000000000f0f00000f0f00000f0f00000f0f00000cccccccc88888888cccccccc88008800ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffff0000aaaa0000ffff0000aaaa0000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000cccccccccccccccccccccccccc00cc00ff00ff0000000000ff00ff0000000000ccccccccccc0ccc0cccccccccc00cc00ff00ff00aa00aa00ff00ff0000000000cccccccccc88cc88cccccccccc00cc00ff00ff00ee00ee00ff00ff00cc00cc00cccccccc88888888cccccccc00000000
  | 0, 3 => 0xcccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffffffaaaaaaaaffffffffaaaaaaaa555555555555555555555555fffffffff0f0f0f0f0f0f0f0f0f0f0f0a0a00000ff00ff00cc00cc00ff00ff00cc00cc00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc88888888cccccccc88888888
  | 0, 4 => 0xfffff0f000000000fffff0f000000000f0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff0000000000ffffffffffffffffffffffffaa00aa00ffffffffaaaaaaaaffffffffaa00aa00ffffffff00000000ffffffff00000000
  | 0, 5 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000ffffffffccccccccff00ff00cc00cc00cccccccc00000000cccccccc000000000000ffff0000ffff0000ffff0000ffffffeeffeeaaaaaaaaffccffcc00000000ffffffffaaaaaaaaffffffff00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 0, 6 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffff8888ffff8888ffff0000ffff000000ff00ff00ff00ff00ff00ff00ff00fffffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffffffffffff00ff00ffffffff88888888ffffffff0000000055555555555555555555555555555555ff00aa00ff00aa00ff00aa00ff00aa00
  | 0, 7 => 0xffffffffffffffffcccccccc00000000ffffffffffffffffffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000fff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000
  | 0, 8 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ff00ff0000ff00ffff00ff0000ff00ffffaaffaaffaaffaaff00ff00ff00ff000ff00ff00ff00ff00ff00ff00ff00ff0ffffaaaaaaaaaaaaffffaaaa00000000cccccccccccccccccccccccc00000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffffccccccccffffffff00000000
  | 0, 9 => 0xcccccccccccccccccccccccc88008800ffffffffffff0000ffffffffffff000000000000ffffffff00000000fffffffff0f0a0a0f0f0a0a0f0f0a0a0f0f00000ffffffff00000000ffccffcc00000000cccccccccccccccccc00cc00cc00cc00fcfc0000fcfc0000fcfc0000fcfc0000fc00fc00fc00fc00fc00fc00fc00fc00
  | 0, 10 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffaaaaffffffffffff00000000aaaa8888aaaa8888aaaa8888aaaa888855aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00cc00cc00fafafafafafafafafa00fa00fa00fa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 11 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0aa55aa55aa55aa55aa55aa55aa55aa55000000005555555500000000ffffffffffff8888ffff8888ffff8888ffff8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000ff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000cccc0000cccc0000f0f0f0f0f0f0a0a0f0f0f0f0f0f00000
  | 0, 12 => 0xffffffff0000f0f0ffffffff00000000ffffccccffffccccffff0000ffff0000fff0fff0fff0fff0fff0fff0fff0fff0ffffccccffffccccffffccccffffcccccccc8888cccc8888cccc0000cccc0000ffffffff00ff00ffffffffff0000000033333333333333333333333333333333ffffffffaaaa0000ffffffffaaaa0000
  | 0, 13 => 0xffffffff88888888ffffffff88888888a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffaaaa00000000ffffaaaa00000000cccc8888cccc8888cccc8888cccc8888ffffffffaaa0aaa0ffffffffaa00aa00ffffffff0000ffffffffffff0000ff00ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffff0000ffffffffffff00000000
  | 0, 14 => 0xffffccccaaaa8888ffffcccc00000000ffffffffaaaaaaaaffffffff0a0a0a0a000000000000000000000000ffffffffffffffffaaaaaaaaffffffff88008800fcf00000fcf00000fcf00000fcf00000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0fcfccccc00000000fcfccccc00000000a8a88888a8a88888a8a88888a8a88888
  | 0, 15 => 0xff00ff0000000000ffffffffffccffccffccffccffccffccff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffaa0000aaaa0000ffaa0000aaaa0000fefefefeaaaaaaaafcfcfcfc00000000fffafffaaaaaaaaafff0fff000000000ffffffff00ff00ffffffffff00ff0000f0f0f0f0f0f0f0f00000000000000000
  | 1, 0 => 0xfff0fff000000000fff0fff000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffffffff0f0f0f0fffffffff0f00000f00ff00ff00ff00ff00ff00ff00ff00fffffffffaaaaa0a0ffffffffaaaa0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaaaa00aa00aa00aa0088888888888888888888888888888888
  | 1, 1 => 0xcccccccccc00cc00cccccccccc00cc00cccccccccccccccc0000000000000000aaaaaaaa55555555aaaaaaaa55555555f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cc88cc88cc88cc88cc88cc88cc88cc88aa00aa00aa00aa00aa00aa00aa00aa00ffffaaaaffffaaaaffffaaaaffffaaaaaaaa8888aaaa8888aaaa0000aaaa0000
  | 1, 2 => 0xffff8888ffff8888ffff8888ffff0000ffa0ffa0ffa0ffa0ffa0ff00ffa0ff00aaaaaaaa88888888aaaaaaaa00000000ffffffffffaaffaaffffffffff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffaaaaaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000ffffffffaaaaaaaaffffffffaaaaaa00
  | 1, 3 => 0xfcf0ccc0fcf0ccc0fcf0ccc0fcf0ccc0ffffcccc00000000ffffcccc00000000ffffffffa8a8a8a8ffffffff00000000ffffffffccccccccffffffffccccccccffa0ffa0ffa0ffa0ff00ff00ff00ff00fffffffffafafafafffffffff0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f000000000aaaaaaaa00000000aaaaaaaa00000000
  | 1, 4 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f000003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cfffffffffff0fff0ffffffffff00ff00fc00cc00fc00cc00fc00cc00fc00cc00fafafafafafafafafafafafafafafafaffaa0000ffaa0000ffaa0000ffaa0000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaaaaaaaaffffffffa000a000
  | 1, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f000ff00fff0ff00fff0ff00ff00ff00ff000000000055555555000000005555ffffffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffff00000000ff00ff0000000000ffccffccaa88aa88ffccffcc00000000ffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00000000
  | 1, 6 => 0xffffccccffffccccffffccccffff00005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a33333333333333333333333333ff33ff0000ffff5555ffff0000ffff5555ffffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffaaaa8888ffffffff00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 1, 7 => 0xcccccccccccccccccc88cc88cc00cc00fffff0f0fffff0f00000000000000000fcfcfcfca8a8a8a8fcfcfcfc00000000fcfcfcfc00000000fcfcfcfc00000000ffffffffaaaaaaaaffffffffaa000000ffaaffaa00000000ffaaffaa00000000fff0fff0fff0fff0ff00ff00ff00ff00ffffffffa0a0a0a0ffffffffa000a000
  | 1, 8 => 0xff000000ff000000ff000000ff000000ffffffffa0a0a0a0ffffffffa0a00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00ffccffccffccffccffccffcc00000000ff0000ffff0000ffff0000ffff0000fffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc33cc33cc33cc33cc33cc33cc33cc33cc00ffff0000ffff0000ffff0000ffff00
  | 1, 9 => 0xfafafafafafafafafafafafa00000000ffffffffffffffffff00ff00ff00ff00aaaaaaaaaaaaaaaa0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffccffccffccffcc0000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa888800000000555555550000000055555555ffffff00ffffff00ffffff00ffffff00
  | 1, 10 => 0xcccccccccccc8888cccccccccccc8888ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffff0000ffff0000bbbbbbbbbbbbbbbb3333333333333333ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffffffffffffffff0000ffffffffffffffff5500550055005500
  | 1, 11 => 0xf0f0c0c0f0f0c0c00000000000000000fffffffff0f0f0f0ffff0000f0f00000ffccffcc00000000ffccffcc00000000ff00ff00ff00ff00ff00cc00ff00cc00ffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffffcccc0000cccc0000fffffffffffffffffff00000fff00000ffffffffaa00aa00ffffffffaa00aa00
  | 1, 12 => 0xffaaffaaffaaffaa0000000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffff00ff00aa00aa00fffff0f0fffff0f0ffff0000ffff0000000000003333333300000000ffffffffffffffffffffffffff0fff0fff0fff0fffffffffffffffffffff0f0fffff0f0f
  | 1, 13 => 0xffffffffffffffff0f0f00000f0f0000fffffffffffffffff0f00000f0f00000ffffffffffffffff5555555555555555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffff00330033ffffffff00330033ffffffffffffffff0f0f0f0f0f0f0f0fdddddddddddddddddddddddddddddddd44444444444444444444444444444444
  | 1, 14 => 0xffffffaaffffffaaffffff00ffffff00fcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f0f0f000f00000000000fffffffffffffffffff0fff0fff0fff00000000000000000ffffffffffffffffffff0000ffff0000cccc0000cccc00000000ffff0000ffff0000ffff00000000ffffffff00000000ffffffff0000ffff
  | 1, 15 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffaaaaaaaa0000000000000000cc888888cc888888cc888888cc88888800000000ffccffcc00000000ffccffccfafafafafafafafa000000000000000000ff00ff00ff00ff0000000000000000ffccffccffccffccff00ff00ff00ff0055505550555055505550555055505550
  | 2, 0 => 0xfffffffff0f0f0f0fffffffff0f0f0f0eeeeeeeeeeeeeeeeee00ee00ee00ee00ffffffffffffffffffffffff55555555ffffffffa0a0a0a0ffffffff00000000f0f0fff0f0f0fff0f0f0fff0f0f0fff0ffffffff0000ff00ffffffff0000ff00fafafafaf0f0f0f0aaaaaaaa000000000000000000000000000000ff000000ff
  | 2, 1 => 0xf0f0f0f0c0c0c0c0f0f0f0f000000000000000000000000055555555ffffffffffffffff0a0a0a0affffffff0a0a0a0aaaaaaaaaaaaaaaaa8888888800000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000ffffffff00000000ffff0000a8a8a8a8a8a8a8a80000000000000000ffccffccccccccccffccffcccccccccc
  | 2, 2 => 0xf000f000f000f000f000f000f000f000000000000000000fff0fff0fff0fff000000000000000000f000f000f000f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222cccccccccccccccc888888880000000000000000ffffffff0000000000000000f0f0f0f0f0f0f0f03030303030303030
  | 2, 3 => 0x555555555555555555ff55ff55ff55ffcccccccccccccccccccc8888cccc8888cc88cc88cc88cc880000000000000000c0c0c0c0c0c0c0c00000000000000000fffffffffffffffffafa0000fafa0000ffffffffccccccccffff0000cccc0000ffaaffaaaaaaaaaaff00ff0000000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 2, 4 => 0xccccccccccccccccffff0000ffff0000ffffccccffffccccaaaaaaaaaaaaaaaa2222222222222222fff0fff0fff0fff00000000000000000ffffffffffffffffffffccccffff0000bbbbbbbbbbbbbbbb0000000000000000fffffff0fffffff0ffffff00ffffff00ffffaaaaffffaaaaffff0000ffff0000
  | 2, 5 => 0xffff0000fffffffffffffffffffff000f000f000f0008888888888888888888800008888000000ffffff00ffffff00ffffff00ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaa0000000000000000fffffffffffffffff0f0f0f000000000
  | 2, 6 => 0xf0f0f0f0a0a0a0a000000000000000000000000000000000fffffffff0f0f0f0ffa0ff00ffa0ff00ffa0ff00ffa0ff00ffccffccffccffccffccffccffccffccffffffffffffffff3030303030303030ffffffffffffffff3333333333333333ffffffffffffffff00ff00ff00000000aaaaaaaaaaaaaaaaaa00aa0000000000
  | 2, 7 => 0xffffffffffffffffcc00cc00cc00cc00f3f3f3f3f3f3f3f30000000000000000fffff0f0fffff0f0ff00f000ff00f000cc88cc88cc88cc88cc00cc00cc00cc00ffff0000fafa0000ffff0000fafa0000dddddddddddddddd5555555555555555ffffffffffffffffaa000000aa000000000f000f000f000f00ff00ff00ff00ff
  | 2, 8 => 0xf0f00000f0f00000f0f00000f0f00000000000000000ffccffccffccffccf5f5f5f5f5f5f5f55555555555555555a0a0a0a0a0a0a0a00000000000000000ffaaff00ffaaff00ffaaff00ffaaff00fff0f0f0fff0f0f0ff000000ff000000ffffccccffffcccc0000000000000000ffffffffffffffffffff3333ffff3333
  | 2, 9 => 0xffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f00000f0f0f0f0f0f000000000000000000000aaaaaaaaaaaaaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c05555ffff5555ffff5555ffff5555ffff88888888888888880000000000000000ffff00ffffff00ff0000000000000000f0f0fffff0f0fffff0f0fffff0f0ffff
  | 2, 10 => 0xcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffcfcfcfcccccccccf0f0f0f000000000ffffffffffffffffffff5555ffff5555fafaaaaafafaaaaaf0f00000f0f00000000000000000000033333333ffffffff000000000000000000ff00ff00ff00ff00000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505
  | 2, 11 => 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0faaafaaafaaafaaaf000f000f000f0000000ffff0000ffff000000000000000000000000ffff000000000000ffff00000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffffffffffffff000000000000ccffccffccffccff0000000000000000
  | 2, 12 => 0xffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ffffffffffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a00000a0a0000033ff33ff33ff33ff33ff33ff33ff33ffccccccccddddddddccccccccddddddddf0f000f0f0f000f0f0f000f0f0f000f0000000000000000033ff33ff33ff33ff
  | 2, 13 => 0xffff0000ffff0000ff000000ff000000ccccccccccccccccccc0ccc0ccc0ccc0fcccccccfcccccccfcccccccfcccccccffffffffffffffffffff0000f0f00000ffffffffffffaaaaffffffffffff0000fe00fe00fe00fe00fe00fe00fe00fe00ffff0000ffff0000ffff000000000000ffffffffffffffffcccccccccccccccc
  | 2, 14 => 0xffffffffff00ff00ffffffffff00ff00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffff1111111111111111ffffffffffffffffa000a000a000a0000000000000000000fcfcfcfcfcfcfcfcccccccc0ccccccc0ccccccc0ccccccc0ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffff00ffffff00
  | 2, 15 => 0x30f030f030f030f030f030f030f030fffffffffffffffffff00ff0000000000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0fffffffffffffffffffffffff0f00000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0af0fff0fff0fff0ff0000000000000000ffffffff00000000ffffffffaaaaaaaa00005555000055550000555500005555
  | 3, 0 => 0xff00fa00ff00fa00ff00fa00ff00fa00ffff0000ffff0000ffaa0000ffaa0000ff00ffff00000000ff00ffff00000000fcccfcccfcccfcccfcccfcccfcccfcccffffffffffffffffff000000ff0000000000ffaa0000ffaa0000ffaa0000ffaafffff0f0f0f0f0f0ffff000000000000ffffffffffffffffffff0000aaaa0000
  | 3, 1 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0fafaf0f0fafaf0f0aaaa0000aaaa00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0000ffff0000ffff0000ff000000ff00aaffaaffaaffaaff0000000000000000ecececececececececececececececec0303030303030303030303030303030300ff00ff55ff55ff00ff00ff55ff55ff
  | 3, 2 => 0xffffffffffffffffffaa0000ffaa0000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0f0fffff0000ffff0f0feeeecccceeeeccccaaaa0000aaaa0000fcf0fcf0fcf0fcf00000000000000000ffffffffffffffff0033003300330033cccccccccccccccccccccccccccc0000ffff0000ffaa0000ffff0000ffaa0000
  | 3, 3 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa000000fcfc0000fcfc0000fcfc0000fcfcf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffff00ffffff00ffffff0000ffff0000fffffffff0f0f0f0ffffffff00000000ffffffffffffffff0c0c0c0c0c0c0c0cffffffffffffffffffccffccff00ff00000000000000000000000000aaaaaaaa
  | 3, 4 => 0xffff0000fff00000ffff0000fff00000ffffffffffffffff0f000f000f000f0000000f0f00000f0f0000ffff0000ffffffffffffffffffff3333000033330000ffffffffffffffffffffffff333333330000000000000000f0f0f0f0f0f0f0f0f0f08080f0f08080f0f08080f0f08080cccccccccccccccc4444444444444444
  | 3, 5 => 0xaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0eeeeeeeeeeeeeeeeeeee0000eeee0000cccccccccccccccc0c0c0c0c0c0c0c0cffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f0f0f0f0f0f0f0c0c00000c0c00000ffff0000ffff0000ffff0000aaaa0000f0a0f0a0f0a0f0a0f000f000f000f000
  | 3, 6 => 0xffff0000ffff0000ffff0000f0f00000ffffffffffffffffaaaaaa00aaaaaa00ff22ff22ff22ff22ff22ff22ff22ff22fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff000f000f000f000f00003333000033330000333300003333ffffffffffffffffffffff00ffff0000ffff0000ffff0000fcfc0000fcfc0000
  | 3, 7 => 0xffffffff00000000ffffffffccccccccffffffffffffffffcccccccccccc0000cccccccccccccccccccccccc88888888ffffffffa000a000ffffffffa000a00000000000000000000000000000ff00fffffffffff0f00000fffffffff0f00000fcccfcccfcccfcccf000f000f000f000dddddddddddddddd0000000000000000
  | 3, 8 => 0xfffc0000fffc0000fffc0000fffc000055557777555577775555777755557777b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b000000000ffffcccc00000000ffffccccffffffffffffffffffccffccffccffccffffffffffffffff4444444444444444ff00ff00fc00fc00ff00ff00fc00fc00fffffffffffffffffcfc0000fcfc0000
  | 3, 9 => 0xf0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff00000000ffffaaaa00000000ffffffff000f000fffffffff000f000ff0f0f0f0f0f0f0f0c000c000c000c000ffaaffaaffaaffaaffaaff00ffaaff00ffff0000aaaa0000ffff000000000000ffffffffffffffffffaaffaaff00ff00cccccccccccccccc8888000088880000
  | 3, 10 => 0xffffaaaaffffaaaa333333333333333333ff33ff33ff33ff000000000000000000ff00ffffffffffff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ff00ff00ffffffffff00ff00ff00ff00ffffffff55555555ffffffff5555555555555555000000005555555500000000
  | 3, 11 => 0xfff0fff0fff0fff0fff0fff0fff0fffffccccccffccccccffccccccffccccccffffffffaaaaaa00ffffffffaaaaaa00ffffffffffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00ffff0055ffff0055ffff0055ffff00550303ffff0303ffff0303ffff0303ffff30f030f030f030f030f030f030f030f0
  | 3, 12 => 0xffffffffffffffffffffaa00ffffaa00ff00ff00ff00ff00aa00aa00aa00aa00cccccccccccccccccc000000cc000000aaaaa0a0aaaaa0a0aaaa0000aaaa0000ffffffffa0a00000ffffffffa0a00000ffffffffffffffffff33ff33ff33ff33ffffffffffffffffcccccc00cccccc00ffffffffaa000000ffffffffaa000000
  | 3, 13 => 0xcc00cc00cc00cc0000000000000000ffff0000eeee0000ffff0000eeee0000ffffffffffffffff00ff000000ff00008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff03030303ffffffff03030303
  | 3, 14 => 0xff00ff00ff00ff00ff00aa00ff00aa000000000000000000ffffffffaaaaaaaa00000000000000000000aaaa0000aaaac0c0c0c0c0c0c0c0c000c000c000c0000055ffff0055ffff0055ffff0055ffffdd00dd00dd00dd00dd00dd00dd00dd000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a333333333333333333333333ffffffff
  | 3, 15 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000ffffffff00000000fff0fff00000000000000f0f00000f0f00000f0f00000f0f33333333333333333333ffff3333ffffffffffffcccccccc0000000000000000ffffffffaaaaaaaaff00ff00aa00aa00ffffffffffffffffffffffffffffff00f0f0c0c0f0f0c0c0f0f00000f0f00000
  | 4, 0 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0eeeeeeeeeeeeeeee0000000000000000ffffffffffffffff0a0a0a0a0a0a0a0af0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0ffffffffffffffff0f0f0f0f00000000fa00fa00fa00fa00fa00fa00fa00fa000000000000000000ffffccccffffcccc
  | 4, 1 => 0xffffffffffffffffffffcc00ffffcc00fcfcfcfcfcfcfcfcfcfc0000fcfc0000ffffffff33333333ffffffff33333333333333330000000033333333000000000000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffffffffffffffffffcc0000ffcc00003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 4, 2 => 0x77777777777777777777777777777777ffff0303ffff0303ffff0303ffff03030000000000000000c0c0c0c0c0c0c0c0ff00ff00ff00ff00ff00ffffff00ffff00000000000000008888888888888888ff00ee00ff00ee00ff00ee00ff00ee00aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 4, 3 => 0xaaaa8888aaaa88880000000000000000ff00ff00ff00ff00ff00ff00fffffffffffffffffffffffff0000000f00000000000ffff0000aaaa0000ffff0000aaaaccccc0c0ccccc0c0cccc0000cccc0000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffffffffff3f3f3f3f3f3f3f3faaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 4, 4 => 0xffffaaaaffffaaaaff00aa00ff00aa00cccccccccccccccccc00cc0000000000ffffffffffffffffff00cc00ff00cc00fff0fff0fff0fff0fff00000fff00000ff00ff00ff55ff55ff00ff00ff55ff5533223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8ffffffffffffffffffffffffcccccccc
  | 4, 5 => 0xfff00000f0f00000fff00000f0f00000000000000000000000000000ccccccccffffffffffffffff2222222222222222eeeecccceeeecccceeeecccceeeecccc005500550055005500ff00ff00ff00ffffffffffffffffffffccff00ffccff00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaaf
  | 4, 6 => 0xffffffffffffffffc000c000c000c000ffffffffffffffffeeee0000eeee0000ff88ff88ff88ff88ff88ff88ff88ff88cf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f00000000aaaaaaaa0000000000000000ffffffffffffffff0000000033333333ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0f
  | 4, 7 => 0xff00ff33ff33ff00ff00ff33ff33ffffffffffffffffff5555555500000000fcfcccccfcfcccccf0f00000f0f00000ffffffffffffffffff55ff55ff55ff55ffffffffffffffffffff0000ff000000ffffffffffffffff5555000055550000000000000000000055ff55ff55ff55fffff0fff0f0f0f0f0ff00ff0000000000
  | 4, 8 => 0xffffffffffffffff0000ff000000ff00fffffffff0f0f0f0fffffffff000f0000000000055ff55ff0000000055ff55ff0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affffffffffccffccffffffffff00ff00ffffffffffffffff777777777777777733333333777777773333333377777777f5f5f5f500000000f5f5f5f500000000
  | 4, 9 => 0xffaaffaa00000000ffaaffaaffffffff00005555ffffffff00005555eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaccccddddccccddddccccddddccccdddd000000ff000000ff000000ff000000ffcccc8888cccc88880000000000000000ffff000fffff000fffff000fffff000fffffaaaaffffaaaaffffaaaa00000000
  | 4, 10 => 0xaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaacccccccccc88cc88cccccccccc88cc88ffffccccffffccccffffcccc00000000cc00cccccc00cccccc00cccccc00ccccffaaaaaaffaaaaaaff000000ff000000eeeeeeeeaaaaaaaacccccccc00000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 4, 11 => 0xffffffffffffffffffffffffcccc0000ccccccccccccccccc0c0c0c000000000ffffffffffffffff0055005500550055ff008800ff008800ff008800ff008800ff00ff00ff00ff00ffaaffaaffaaffaaffccffccffccffccffccff00ffccff00000000000000000000cc00cc00cc00ccf0f0f0f0f0f0f0f0a0a00000a0a00000
  | 4, 12 => 0xcc88cc8888888888cc88cc8888888888ffffffff0000ffff0000000000000000aaaaaaaaaaaaaaaaaa000000aa000000ffffffffffffffffaaaaaaaaaa00aa00000000000000000000ffffff00fffffffc00fc00cc00cc00fc00fc00cc00cc000000000000000000fafafafafafafafaffffffffffffffffa0a00000a0a00000
  | 4, 13 => 0xaaaaaaaaaaaaaaaa880088008800880054545454545454545454545454545454ffffffffffffffff0000000055555555ffffffffffffffffffff0000cccc0000fcfcfcfcfcfcfcfcfcfcfcfc00000000ffffffffccccccccffffffffcc00cc00aaaaaaaaaaaaaaaaa000a000a000a000ffffccccffffccccffffcc00ffffcc00
  | 4, 14 => 0xffffffffffffffffffffffff0f0f0f0fffffffffffffffffffffffffff000000ffff0a0affff0a0affff0a0affff0a0a000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00ffabababababababababababababababab0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3fffffffffffffffffcccccccccc00cc00
  | 4, 15 => 0xaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a880808080808080808080808080808080c0c0c0c0c0c0c0c0c0c0c0c000000000ffaaffaaffaaffaaffaaffaaff00ff0057575757575757575757575757575757cccfcccfcccfcccfcccfcccfcccfcccfaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffffffffffffff0303030303030303
  | 5, 0 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000000000cccccccc00000000cccccccceecceecceecceecceecceecceecceeccaaaaaaaaaaaaaaaa8888888888888888fafafafaaaaaaaaafafafafaaaaaaaaaa000a000a000a000a000a000a000a00000aa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00
  | 5, 1 => 0xccccccccc0c0c0c0ccccccccc0c0c0c05f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00000000000000005555555555555555fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee3333ffff3333ffff3333ffff3333fffffffcfffcfffcfffcfffcfffcfffcfffc
  | 5, 2 => 0xaaaaaaaa88888888aaaaaaaa88888888ffffffffff000000ffffffffff000000ffffffff0f0f0f0fffffffff0f0f0f0ffaaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff0fff0fff0fff0fff0fff0fff0fff0fffccffccff00ff00ffccffccff00ff00ffffffffffffffff0000ffff0000ffff
  | 5, 3 => 0xffffffaaffffffaaffffffaaffffffaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaff00ffffff00ffffff00ffffff00fffffffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 5, 4 => 0xf0fffff0f0fffff0f0fffff0f0fffffffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cc000000cc000000cc000000cc00000000000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 5, 5 => 0xffff000000000000fffff0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff0000000f000f000f000f000f000f000f000f00
  | 5, 6 => 0xee00ee00ee00ee00ee00ee00ee00ee00fcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaff00f000ff00f000ff00f000ff00f000ffff0000cccc0000ffff0000cccc0000ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0fefefefefefefefefefefefefefefefe
  | 5, 7 => 0xfffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055ffffffffffffffff00ff00ff00ff00ff0f0f00000f0f00000f0f00000f0f0000ff55ff55ff55ff55ff55ff55ff55ff55ffffffffffffffffffffccccffffcccc0000ff000000ff000000ff000000ff00a0a00000a0a00000a0a00000a0a00000
  | 5, 8 => 0xcccccccccccc0000cccccccccccc0000ffffffff00000000ffff000000000000fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000ffffffffcc00cc00ffffffffcc00cc0000cc00cc00cc00cc00cc00cc00cc00ccaa88aa88aa88aa88aa88aa88aa88aa880000cccc0000cccc0000cccc0000cccc
  | 5, 9 => 0xc000c000c000c000c000c000c000c000ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff000000000000f0f0f0f000000000f0f0f0f050505050505050505050505050505050ffffffffffffff00ffffffffffffff00ff00ff00ff00ff00ff000000ff00000055005500550055005500550055005500
  | 5, 10 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0aa000000aa000000aa000000aa000000fffffffffcfcfcfcfffffffffcfcfcfcffffeeeeffffeeeeffffeeeeffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x800c1b004005028070640101540a06806040005028030641801540a01c06004175028070181600140a05406050005028130181200140a0440604000503c030380100140d00c0c004005028070180b00140a01c09004005020070180101540400c02004005
  | 6, 0, 0 => 0x8036018010003560a43400c0c0040060cc0800c060040060c80a00c06004316080300bc010b8246028030b4060b000608003024010002b60282a00c060040060a40a00c2800400609c0a00c260040060800a018250002460800a08c060580060880a01c060040060840a00c060040060800a00c0607c1e60740a00c060041c6
  | 6, 0, 1 => 0x284b00c0612800608049120470002460740a00c060040560740a00c1900405602846018010002460800a114060dc0060f80a01c060600060800a0040011024610c0a00c0600400602815018421040060f80400c060040061000a00c0606000602807018010fc0060f80800c010003d60f0030ec010003a6080390e037000246
  | 6, 0, 2 => 0x800a00c0115c2460a40800c060040060740a00c0600456615403018010002b60a43900c060040060803600c060045460800a0180114c2460800a148061080060800a00c510045060800a00c0613c0061380f00c0900400602803024010004d60a40a00c060043160800a00c4c0040060800a00c060500060c80a01801000356
  | 6, 0, 3 => 0x19c03018010002b6080660c0060040060a40a194380040060806400c0618c0061880a00c060043160a40a00c060006160c80a00c060600061800a00c1b0040060800a00c5f1502461000a01c060040060800a01801178246028030540900400602803018010c45d60805c00c060045b60805a018591502460800a00c58004006
  | 6, 0, 4 => 0x280701802004006028031c4061c02460840a00c0600431602003018010000561bc0a00c061080060a40a00c0604800608003124471b82461b4030186c0b8246080030a0591502460800a00c281280060a403004000f42b61ac0a00c060040061a803018010002b61a40a00c060040561a00a00c010003d60a40a01801000356
  | 6, 0, 5 => 0x28031f4010002460f87c00c060040060a40a00c2f0040060a40a04406004006028031ec0600400602806004000d45d60287a00c060040061e40a00c0600400609c03030010007861dc0a00c060040061d80a00c010003d602803018001845d602807018010007561d00a00c06004006080031cc011c82461a003018010002b6
  | 6, 0, 6 => 0x28870e0012182460f807018010002b62140a00c3b0040060800a2100100024620c0a00c060040060a40a00c060045460800a00c090040060840a018010003560800a00c820048160f80a01c010003d608003124502002460840a00c060006160cc0a01c060040060a40a00c0606000602806004000d47f60800a1f806104006
  | 6, 0, 7 => 0x800a258060040060800a1202800024608003124061c02460740800c060040560740a00c060049562500a04c060040060800a00c0602c0060a40a24c060048a602003018010009260800a00c910040062400a00c06004006028150188f0008e602803018012342460a40a00c5f0040060800a2308b2282460808900c06004886
  | 6, 0, 8 => 0xa40a00c060c46162740a00c060046e60a43c00c060040060740a018010143562700a00c060400060800a26c8c0040060740a00c0601461608003018160002b60740a00c090040062680a00c990040060803c00c0200400602803064182602460f80800c060040060809700c060040060800a00c160003d60800a11406004866
  | 6, 0, 9 => 0x2940a054060040062840a018010003560f80a00c1906000602807064012602462840a00c060006160800a290280002460800a26ca3004506080a2230012282461a003018010c42b60a40a0c0060040062840800c060040062800a00c060040060800a00c9f0002460800a00c8c0048160a40a018010c43562780a00c06128006
  | 6, 0, 10 => 0x8003124061502460f80a2b0060048a61880a018001843561d80a00c06004006028032ac060580060800a00c0e0040060806600c061b000602803054060580061a006004000d42b6028aa00c060040060800a00c090043162a40a01801000a860800a00ca70040061a003018001842b60800a00c002982460800a00c06128546
  | 6, 0, 11 => 0x800a00caf0048660800a00c012d82460800a00c06000b560f80301801000b460800a00cb30002460f0030ec010007860f80a01c1900400618803018010002b62c80a00c060045460c80a00c062c48060800a2c0af004006080ae018010002b60280301801000ad60f80800c060043161880a00c010003d60a40a00c8c004006
  | 6, 0, 12 => 0x800a018003042460800600400300246028070180110800602003018010fc0060a403124060040060800a00c062fc0060840a00c0602c00609c0303001000be6028032f406004006028032f0471b82462ec0a00c06004006028ba2e4060040062e00a00c060040062dc0f00c060040060a40a00ca30045060800312401218246
  | 6, 0, 13 => 0xa40a00c060046e60280301801014c960a4c831c060040060f80801c060040060800a26c060043161000800c060040063180a00c060040060800a00c06004c560a406004000d42b60800a31006104006080c3018010002460a40a00cc211c0060a40a004000f43560a40a00c001843d6028032f0502002460800a1145f004006
  | 7, 0, 0 => 0x800a00c0600400351c200280301859150247080d301801000d2091cd10800a00c060040070800a00c0600431341c201a403018010b82470f82002803018011b9c200280333c060040070800a3380333006001c200281a01801000cd708003330060002b091c2002806004000d4a8708003018010002b32dc2002803018013282470800a00c5f00472091c290800a01801000357
  | 7, 0, 1 => 0x80d5028dc01801001c3e02803018001844d7080db31c0600400091c202dc0a00c060040070800a01801368000d5c200286511406004007028032f00600431091c203643900c060040070800a00c6c0003d091cd80f80a00c060040070800a00c0635c00091c3e0800a00c0605800709c0a00c0600431091c0a00c06004003584d7080d50280323001001c000840a00c06004006
  | 7, 0, 2 => 0x8003018010002b39dc2002803018e60002473600a00c0600400395c20028e401c0600400738c0a00c0600400135c9a0a40a00c060040070800a00c0600400389c20028e100c060040070800a00c2f00431091c203800a00c060040070800a00c280040037dc2002803018010782470800a00c0600442001c20028de00c06004007028dd00c0600061091c0a00c060044a0004d7
  | 7, 0, 3 => 0xf80a0180100035135c2902803308060040070800a01c0600400239c2002845018010008a70800a0180018435091c200d80301801000807080d50280301837001c200f003018010008e70800a00c0600400255c20028650e0001842470800a120010003d091c2902803018010000570800a00c063a4e8091c3e0800a00c280040071000a03c0301801001c6d028030bc01000247
  | 7, 0, 4 => 0x8003000610f42b091c2028803230010002470800a00c0200400141c2002803018ec2002473ac0a00c0600400091c0a00c062c4801342470800a00c060c461239c0a00cbc018010007870280301801000ea135c9e0280301800184247080890c0060042e091c2000c061b0000ac247080891980301801001c0a37406004000d42471a02000c06004000adc270280301801000787
  | 7, 0, 5 => 0x800a3d0032bc01001c200280323001000cd7080643540301859001cf31b40a00c06004007080d500c06004f2001c200280301801000f173c0200280301801001c2002803004000f4ef70f0030183b00400091c2002803018ee0006170800a00c0623c00239c2002803018ed0c46173600a01c0600400091c20028ce00c001843d70800a00c2f004001e1c2002803018180c4247
  | 7, 0, 6 => 0x800a018010c435239c9e02806004000d42470f8200d00303001001c0a00c06004003f02470800a00c010003d091c2002803018010c4fb70800a018010c4353e9c3e02815018011040070800a3384801801001c20028f90180110400708048018010002b091c2002803018013e0247080f70280301801001c0a01c060ec010002470800a12006004003d9c2002803018f5004007
  | 7, 0, 7 => 0x800a00c06060001e1c2002803019060040074142002803018010c5d0402803018010005070800a018ee004000d5c2000d03004000ac2470800a018013b4310d5c20028ce004000f4357080010003d0d42b091cd5028ba00c0600400740803018010002b091c2002803018010010170800a00c0600400401c20028033fc0100024702803018010004d3f9c2002803018fd000247
  | 7, 0, 8 => 0x800a3380306401001c200280330847000f6702803018af00400135c2000c19004000ac2470f80a00c1501800185c0a00c06004001350a70800a3e40301800185c2002803018011b90970800a00c0600005185cf30803900c060040070800a00c5f00080091c203540a00c0622c0070800a4200610400091c2033803018001842b741c0a00c3b004000e9c200280301837000cd7
  | 7, 0, 9 => 0x800a00c0600400441c0312406004001342470800a00c0643c01001c2002803018010010e73cc200200301801001c20028ce00cc211c0070800a00c8c0040039dc2002003018180002474340a00c010003d091c0a12cce00c0600400708003308470002b091c0a00ccc1c4060002473cc0a21c0301801001c2002803018010010c70800a00d0b00400091c20028b033806004007
  | 7, 0, 10 => 0x800a01801000050d5c200281a01801000247138d503c0301801001cd10740a00c060040070800a4600100117091cd502803018010004d70806400c0616400335c2002803018010011670800a0c00600400239c2033806004000d42b70a40a00c0600400141c2002803018010011570800a00c0645113091c2002803018010011270800a00c0600431445c0a03c0301802004007
  | 7, 0, 11 => 0x800a00c0647800091c0a2e80301801000cd7080d50280328c01141c0a00c010c43d1342471002002803004000f5c0a03c0301801000757028032f00600061091c20028030188b0011d70800a00cc211c00471cba28803018010002470f80a05406004000d5c20028f90180100035709c0a00c0600061091c200280346c060040070800a4680301801001c200280346406004007
  | 7, 0, 12 => 0x81260280301801001c20320c7004000f4247180d50280301801001c2002803018001852570800a00c0600431491ca102803018010005b70800a00c5f00431091c2048c0a00c06004007080a200c0622c00091c2002803018001852270800a00c06004541e1c204840a00c060040070740a00c0600442001c20028030bc001842470812002803018010c5c2002803018010011f7
  | 7, 0, 13 => 0x800a00c064b801001c2002803018010012d7080c8018010012c091c0a2f006004000d42470740a00c06004981e1c20028034ac004a82470800a00c0622c00335c20028030180116c8070800a00c8c0048a091c2002830018010012970808900c010b83d091c2002803024010002470740a00c064a001001c0a00c06005270004d709c0a0180100035091c3e1a40a00c06004007
  | 7, 0, 14 => 0x28ce00c0600431135c1d020030180126024741c0a338030ec01001c03018010c42b1342471002000c06004000add0700c3b004000ac24728803018010004d091c0a00c010003d1347870800a168010003d091c0a00c06001321844d70800a1f80301801001c2002806004000d53170800a0bc0100035091c20028030180100130702803018010012f135c2002803004860f4247
  | 7, 0, 15 => 0x800a00c8c00400091c204ec03018010002470800a00c06004004e9c2002803018010013973cc0a3740301801001c0a2e80301801000e770800a00c5f004001e1c2002803018010013871380f00c0600400335c2002803064010013774d8200280301801001c2002935018010002470800a00c01000810f5c2002934104000f42470001d02803018010158200280301800185337
  | 7, 1, 0 => 0x80d502803018b1201c20028030180124831702803330060004d091c205000a00c060006170800a00c060053f0c5c2002803018001853e702803018010004d32dc200280328c01140cd70800a0180018435239c200e403018010012470808933803018010b9c20028034f4060040070800a00c060053c001c20320ce31c060040070800a00c06000613edc2002806000610d4fa7
  | 7, 1, 1 => 0x800a00c010c4ea0f5c20028030180151431708003018010002b511c03018010002b1347870805a018010002b091c3e0800a148060040070814331c0600400091c2002803508060040070800a00c0622c0039dc20028ce00c060048670800a3700600400091c0a21c030180100124708003018012182b091c2002803004000f54170800a17c3800400091cf30800a19438004007
  | 7, 1, 2 => 0x808900c060054b091c2002803018370002470800a00c062c480529c2002806004000d5497080035200100147091c9c028030b0000f42470002902803018010c582002806004000d4fb70800a4d0ce01841001c20028030041f0003d70800301801000810adc204d006104000ac2470800a24c060048a1e1c200294600c060040071800a00c0600400335c20028ce16806004007
  | 7, 1, 3 => 0x800a1140600441001c0a00c06004005442470800a00c0114150091c2053c0a00c0600400703c030194e00400091c2902803018010002e70800a2e403004000f5c3e0800a00c060043170800a00c010014d0f5c0a00c0600400134e770800a00c02004000f5c2002803004000f4fa70800a00d4c00400091c330280f00c060040071a00a00c06004000adcf308003004000f42b7
  | 7, 1, 4 => 0x3600a00c010003d091c2019003018590002470800a00c01001570f5c2002803019560040070800a00c06004e50c5c0a00c061b0001342470740a00c0626061091c205540a00c060043170800a00c010003d1d5c2002803019540040070800a00c011b83d091c2002803018010015370800a00c01000ed0f5c20028030180018511708003018010002b505c2002803018010c5527
  | 7, 1, 5 => 0x800a00c010003d4a5c2000c06008010002b708003018010002b3e9c204800a00c060006170800a00d5e00400091c20028030195d00400708003018001842b571c0a00c001843d1342470f80a00c060040056dc9c028ce00c060b00070800a00c010015a091c9c00c060b0000ac2470f80800c0600400091c200295900c010003d7080030180107c000adc2002806004000d5587
  | 7, 1, 6 => 0x800a4d00600163091c2002803018011b8f672700a068060b000091c3e0803900c060040070800a1140301800185c200280317c001842470740a0180126035091c200280301962000247080b900c06004000adc2002961004000d42472780a00c0600454091c2002803018010016070800a00c010005b0f5c2000c06004005342b70800a00d5f00431091c2002806004000d5117
  | 7, 1, 7 => 0xf8200200301801001d6b0800a00c060040070800a01c0600431091c200296a0180100024708003018010002b1d5c20028ce00c060046e7344205a40301801001c2000c060046e0ac2470a40a00c0600459001c2000c06004003b42b70800a00c065a01f001c201980a00c010003d70803c00c0600431091c2059c03018015982470800a00c0600565205c200280301801001647
  | 7, 1, 8 => 0x250290280301801001c20028650e0010012470815900c06004000add710800a00c060040570800a3380301816001cd800c06004000ac2470817000d6f01801001c204800a018010003570800a00c065b800091c203540a00c010c43d70800a00c0622c00091c2001801000350ad5c70800a0680600400239c20028035b4060002470800a5b00301801001c0a004000f435134247
  | 7, 1, 9 => 0x800a01c06004001e1c2002803018372182470806600c06004000adc3e0280301c060040073cc20028030bc01001c0a00cc211c00134247080030a0010002b091c20028035cc0600400702803064010004d091c20028030197200024708003018010005b0adcf3028032f00600400708003018010002b4a5c0a33803018001844d70800a11406004000d5c2902803018010003d7
  | 7, 1, 10 => 0x800a00c060c4611e1c2000c5f1cc010002470800a00d7600400091c200280328c01140247080d500c06004310adc205c00a00c06004007028ce0180100035135c200280301801001757080d52880301801001c06004000d42b134247080031240600400335c2002803018002486170800a00c06004005d1c20028030193f00061708089028030180116dc0a00c190042c000247
  | 7, 1, 11 => 0x800a01801000355e9c2000c060306c0002470800a018014fc000d5c2002803004310f4cd70800a00c0600400359c000a40a00c060006161800a00c0600400091c2000ccc124060002475e4200280301801001c2000c060042e5e02470800801c0600400091c330800a00c010003d70800a00c00184ea0f5c6f028030182c0002475dc0a054010003d091c290280301801040007
  | 7, 1, 12 => 0x800a004003a83d0d5c2002803018011280070743e02803018010c5c200d0ce00c0c0040070800a018010c4351e1c201905a018590002470f8200280301800185c2002803004005fc2470800a00d7e004000f5c2002803230010008e70800a00c060057d091d7c0800a00c06004007080d50280333006001c2002803018010017b73cc200280301818001c200280600400248357
  | 7, 1, 13 => 0x800a6100610400091c4002803018010004d70800a00d83004000f5c20028030980111c0070f820028650e001001c3308003018010002b70800a00c06000e5185d7705406004000ac2470800a00c2810400091c2000c06004006082470002902806004000d582002830018010c42470800a6040301801001ca50800a00c060040070800a00c0600061549c200298000c06004007
  | 7, 1, 14 => 0x800a00c0662880091c2002803018010c53271000a00c060042c001c2002806004000d55270800a00c4700189091c200280301801000ea70800a0180100188091c20029870180100024708003018010c42b335c2002803018370008e7081863380301801001c202880301801000cd7080640280317c00091c6f0f80a00c0600400761403018010002b091c3e0800a01801000357
  | 7, 1, 15 => 0x2803018012184d091c2002807018001842473442002803018010c5c2002830018010007873cc200280301801151c200f003018001842470f82000c010003d0adc203540a00c061b00070800a01801000e50d5c8900c060042e134247080031240111c00091cc831c06004001342470800a00c010018d091c2000c06004000ad8c7080035f806004000adc2002806004000d58b7
  | 7, 2, 0 => 0x819000c0600400091cf30740a00c06004987080030300163c00091c0a16806004001342470740a00c0606098091c4e02807018010002470806400c0616400239c2902803018b1004007080491200600400091c2002803018010018e7028070180100098091c200280306401000fe70800a00ccc01800335c1d0f80800c0600400708170320c701801001c220800a00c06004007
  | 7, 2, 1 => 0x28ba00c0600400239c2022403018013582e71808900c060042e091c2065403018010002470803c0180100035091c200280301801001947080d500d6f01801001c2002803018011083170800a00c5f0040064dc203540a12006004007028030180100081135c20028030180100192702934018410004d091c2002803018016440070006800c06004000ad82000d83018010002b7
  | 7, 2, 2 => 0x800a00c062bc01001c290280f00c0600400702803018010004d505c2002803018010010a73cc200280317c01001c20028060c4610d42470819c02806004000d5c1d66c0a00c060040070800a00c0600400669c200299900c060040070800a00c064a0010c5c2002803018010c43a70800a00c0600400661c2065ca200c060040073cc0a00c010003d135c203540301996004007
  | 7, 2, 3 => 0x1000a00c1501801001c200280301801001a570800a00c0600061691c200d00303001000be7270290280301801001da30800a00c06000617080d50280306401001c2002803019a20043170800a00da100400091c20190030a059000247080033084911c00091c2000c49018010002470800a00c0600400681c0a054060040067c24708003018010019e091c20028030199d004007
  | 7, 2, 4 => 0x6b00301801001ab091c2002806000610d47870800a00c010c43d091c2002803018016a8007028b900c0600400135c4e03c03018010008e73cc200289301801229c0a00c06004005344d70800a00c001843d335c0a00c06008010004d702803018010004d3e9c206a403018010002470800a00c066a001001cf300c06004000ac4d7081a700c0600400091c200280301801001a67
  | 7, 2, 5 => 0x800a004000f435335c206c40a00c06004007080036c00600400091c20028ce00c06005af702803004000f44d445c2002830018001842470800a00c066b801001c3e0800a00c2f0040070800a00ca300450239c0a00c06004001347570800a00c010003d6b5c0a00c060046e1342470280301801000ed135c2002803330470002471b40a00c010003d091c1d0f80a00c06000617
  | 7, 2, 6 => 0x800a00c0600132185c2002803019b90040070800a00c06004313d9c2002803018010c5b87081b700c0600400091c200280301801001b670743e02806004000d5c2002803018010012f71800a00c0600400239c292240a00c060040070800a6d40600061091c20028036d026004007270200280301842001c200280301801001b370800301859001b2091c1d028030180167c247
  | 7, 2, 7 => 0xc06004000ac4d445dbc02803018010002470805c00c060042e091c200280301801001bb70f8200280301818001c200286500c260040070800a00cc211c00335c200e403004000f42471b403018010002b091c200280306401000cd76e80f00c0600400091c20028ce00c06004317028030a0010004d091c2000c06004310ac2470806600cc701801001c202880301801000247
  | 7, 2, 8 => 0x800a70c030184a001c200280301801001c270800a7040600400091c2019403124010002470800400c0600400091c2000dc0124060040070800a00ccc01800091c2002806004004c83570800a194032bc01001c2002803018010c51c76fc200280301801001ca90f80a00c0600400708006004000d42b335c2002803018003506170800a00c06005be001c2002803019bd000247
  | 7, 2, 9 => 0xa40a7280301801001c200280301928000617080393380301801001c2002803018001843a7028030540600801001c203540a00c060048670800a7240301801001c200280301801001c870a42002803004000f5c2002803018b12008e7081c700c0600400091c2002803018017182470800a00c0171400091c20224d500c060042e7028032f00100050091c0a00c0600400710247
  | 7, 2, 10 => 0x7340a00c0600400091c0a03c03018010000570cc0a00c0600400135c3e0800a00c060045470800a01c0606000091c2002803018017300070800a00c01368000f5c200c006004000b82473cc200f00301801001c20028030192e0043170800a65c0301801001c20020ce00c060040070800a72c0301801001c0a21cce00c06004007028ba018010008a091c000800a00c09004006
  | 7, 2, 11 => 0x800a00c0600400759c200280301801001d570800a75006001d3091c223600a00c0600400702803018010c44d335d07028030ec01000cd73cc200280301831185c0a74803018010004d70800a3382301801001c20028064a0010003570800a01801000350e9c200280317c014fc0077440a00c06005d0091c20028030040073c2470800a00c0668800185dce3540a00c06004007
  | 7, 2, 12 => 0x3cc2002806004310d5de002803018010002470800a19401001df091c2022403018010b8cd70800a019a2004000d5c20029de01841000247080c831c0600400335ddd028030180100024702803018010004d771c3e0800a76c060040070800a00c001843d091c2002803230010c4247081da00c0600400091c2000c06004007642470800a00c01001d8091c2075c0a00c06004007
  | 7, 2, 13 => 0x800a00c060dc31091c200280340c010002470800a1680600400335c2000c49018011b82470800a004000f435091c291900a00c060040074080a00c0600400091de302803018010002470800a00c06004312f9c0a00d83018010004d70800a7880301800185c200280301801218cd70f8200280317c01001c200280301801784007080031240600400239c2000c06004da0002b7
  | 7, 2, 14 => 0x743e0280301818001c200280306401000247081e70280301801001c1d0f80a00c06004057028dd3380301801001c3e0800a24c060048a7360d50280301801001c200280301801000ef70800a3380301800185c20028ce01801001e672780a00c010003d091c2002803230010007870800a00c06000613d9c2002803018017940070800a00c0600400791c200293401841000cd7
  | 7, 2, 15 => 0x800a00c060dc001e1c203540a00c280040070800a33806004000d5c2001801000350ac2470003e02003018010019ac0f803018010002b73cc200283001801001c2002806004000d4f670806400c0616431091c2019438004000ac2470800a00deb00400091c200281a018001842470800a00cc211c00091cd502803018001844d7081ea00c06001e9091de80280301801000247
  | 7, 3, 0 => 0x800a00c01001f1091c20028060e0370002470288700c060dc00091c2002803018010c55c70800a00c06004007c1c2002806004000d5ef7081ee00c0600400091cd502806004000d44d70800a00c06004007b5c9e028ce00c060040070808900c061b02e091c0a2e803018010c424727803018010002b091c200e403018370002470800a00c007b03d091c330280305406004007
  | 7, 3, 1 => 0x800a00c067e001001c20029f701801000247028ba00c06004001e1df60800a00c060040070800a00c06004007d5c2002865120010002470800a00c06005f4001c2000c06004007cc2470800a019f200400091c2002803018011b8cd70806400c06164001e1c3e02803054010003d70800a3e403004000f5c33028032ac060040074340a00c0600400091c2033803004000f42b7
  | 7, 3, 2 => 0x800a00c06000617edc20320c7018010002470800a00dfa01801001c205c00a00c060043170f80305406004000adc203e403018010002b70800a00c0622c001e1d773540a0540600400766c2002803018010c5c4e0800a00c090040071380f00c0600431091c0a00c06004311342477e4200280301801001c20028654b8380040070800a00c0612800201c0a00c0600061134cd7
  | 7, 3, 3 => 0x28032f006004003d9c27028ce00c060040070840a3380301801001c0a7f8ce00c060040071380f00c06004001e1c200285a018010002470800303001001fd091c200280301801001fc71800a00c0600431091c3e0803c00c060040070800a00c0600486091c200280301800184be70800a00ccc0a000091c20028037000600400702806004000d44d335c2022403018010b8247
  | 7, 3, 4 => 0xa40a00c06004000adc208000a00c060040070800a1200600400239c0800c0600400134247080030bc010002b091c2038c0a00c060043170800a00c180003d091c200280301801001ff7028ba0180110400091c200280301801128317028ce00cbc01801001c2002806004000d5fb70f8200280301831185c2002803018010008170800a4d00610400091c2002803000610f48e7
  | 7, 3, 5 => 0x8003018010020a091c2002a0900c060040070800a00c0600565015c3e0800a018010c43570803400ccc03000091c2002803308008202470800a004000f435239c6002803018010007870800a81c060048a091c2002803818010002470800a00c010003d3edc0a00c06004001360570800a00c010003d811c200280380c010002470800a00c010003d809c200280380401140247
  | 7, 3, 6 => 0x800a00cc211c00239c2002803018018540070800a8500301801001c2002803018010021370800a8480600400091c2000c4901800200247080c70180100211091c2002a10018410002470a40a00c060042c001c2000c06060000ac2470820f0280301801001c20028038380600400708003018001842b239e0d02803018008302470a40a00c0600400135c2000c060040082c247
  | 7, 3, 7 => 0x800a00c0600400865c2002803018010001770800a00c06004001d5c2002803308471b82470800a00c0600400861c2002803018011b824708006004000d42b239c200280301801000ed70a40a00c0600447001c2002803018b185c2470800a00c011503d091c2085803018010002470800a00c06004313f9c2000c06004000acfb71909e00c0616400091c0a00c06004da0004d7
  | 7, 3, 8 => 0x800a8780301801001c2000c06004540ac2470800a00c062c480815c2000c49018010c42470800a00c0600431681c200280328c50184247081700280301800185c20028a4018010002470800a00c062bc010c5c200280301a1d00400708003018010021c091c0a00c06000611342470800a00c060061b001c3e0800a0c0060040070800a00c060040055dc3e0800a00e1a004007
  | 7, 3, 9 => 0x800a00c3b09801001d07028030ec010008e71b4d50280301801001c200200301801000fe70740a3380301801261c2002803018003586170800a8900301801001c2002a23018010002470800a00c0600222091c200280301801884247880200280301842001c0a01801000351342470800a00c060045487dc2002803004000f524709c0a00c06004002f9c0a1943800400134247
  | 7, 3, 10 => 0x800a00c068a480091c2002803018018a02470800a00e2701801001cf30800a00c8c00400702803018ee00400135c2002803018010c54a70800a24c012283d091c0a00c06004ed0c44d700c010003d0ac4d091c20028030184a0006170800a00c0600626001c20028a3004500d42470817002806004000d5c2002803894060040070800a00db400801001c0a00c06004311348e7
  | 7, 3, 11 => 0x800a4d00610400239c200d00a00c260040070800a00c0610454091c200280301800184ea70800a1680600400239c2002803018010022d70800a00c068b080091c20028060044a0003570800a00cc20a000091c2002803018010022b708003018010002b491c2002803018011c82470800a8a80301801001c2000c5f004000ac2470800a01801000d60d5c20320c7018010008e7
  | 7, 3, 12 => 0x822f00c0600400091c200f003018010003a70800a018b120035091c200280301800184fe70800a01801000ea0d5c200280301801001dc70800a00c0600400221c2002803018010018c70800a2c03800400091c2022403018010b9297028030180100005135c2024c060048a0ac2470807c00c0600400091c2002803018010022e73cc200280301837001c203540800c06004007
  | 7, 3, 13 => 0x28030bc010004d091c290280331c0600400702803018010004d8cdc2002806004000d4fe70800a1200600080091c9c028030182c0008e708003004003a83d0adc2002803018260006170800a00d8301801001c2002803308502002470800a00c06004008c9c2002803018010c5c2708231028030180116dc2002803004000f5527028030ec0100230091c1d0280301801000757
  | 7, 3, 14 => 0x1b40a00c061b000091c2002803018018dc0070800a2e41501801001c200280301a360040070800a01c010003d091c203540a00c060006170800301801001520adc2002806098010003570800a00c2800400505c2002803018011b88e70800800c0600400335c2002803330060007870288700c0600400335c2002a35018410002470800a00c060043139dc20028038d001000247
  | 7, 3, 15 => 0x803c3380301801001cf30800a00ca300450702806004000d44d3e9c200280301927000617080d502806004000d5cd802815018010002470800a00c060fc00185cf31380f00c06004007080d5028650e001001c20028030080c0040070800a00c06004008e9c2028806004410002470800a00c06004008e5c20028030c4610f42470800a00e3801801001c201900301859150247
  | 7, 4, 0 => 0x28dd00c0600400335c200d003030010008e70800a00cc211c31091c2700c06030010002470800a00c06004318f9c200280301a3d0040070800a0180149c000d5c203218331c060040073cc600280301801001c2028803018001842470800a8f00301801001c20028060043f000357080d500c010003d0adc2002a3b00c0600400708007018010002b091c20028010c43d0d4247
  | 7, 4, 1 => 0x800a00c19004001e1e460800a00c060040070800a00c0600400071c0a24cba01801228247028030180100245091c2002803004009102470a40a00c0603001001e430800a00c060040070800a00c0600400909c20018010c4350ac247080a20180100035091c200280301800184cb70f8200280323001001c200280301800904247028039000600431091c2002806004008fc247
  | 7, 4, 2 => 0x800a00c061b000929c203540a00c2f00400741c0a00c3b00431091cd10800a00c010003d70800a3380320801001c2092403018010002470800800c0600400091c209200a00c060040070800a24c0622c8a091c20028067c8010c424700cbc1240600400091c2000c06004000ae4770cc200280301816001c2000c010003d0accd74800a00c0600400135c2002806004000d4cb7
  | 7, 4, 3 => 0x800a1680600431091c0a00c060040093c2470f80a00c0600431741e4e02803018010002470800a00c0693480091cd108003018010002b70800a00c0607c00201c200280301a4c0002473cc2000c4901801001c2002803018990040070800a0186c00035091c20320c7018010c42470800a1200600061091c2002803004420003d7080c7018010024b091c293200a00c06004007
  | 7, 4, 4 => 0x803900c0600486091c200280301a55000247082540280301801001c2002803018012187870800a00c0694c00091c2002803948060040070808900c060042e1e1c1d0280301801260fe70cd770281501801001c2002803018019440070280301801260c9091c2000c06004420002b7028032f00600400335c203540a00e500040070800a00c06004810c5c2002934018410c4247
  | 7, 4, 5 => 0xf003018010004d091c2002803018010c47570800a00c063b801001c2002803018013b43170800a00c0600400175c20028b900c060043170800a00c060054d0c5c2002a5a00c060040075dc290280301801001c2002803018010025970800a00c0600400961c205b03c00c060040070f8200280328c01141c2000c06006579582470800a16806004001e1c20028c400c06004007
  | 7, 4, 6 => 0x800a00d2e004000f5c400800a018010003570800a2e4060e001001c20028030180100005797c200280301801001c0a21c03018010008e70800a00c060065e001c2002803018010025d7074290280301801001c20028030bc6c00024702807018010b000091c400800a00c060006170800a56403018010c5c3e0280f00c060043170800a9700600400091c2002a5b00c06004007
  | 7, 4, 7 => 0x3cc20028010003d0d5c2002803018010026470800a00c060040098dc9e0285a018010002470800a9880600400091c0a01801000351347870800a00e6101801001c0a00cc22f0470002473cc2002803000610f5c210280301801000247029343740610400091c290293400c060040070800a00c0600400981c1d0280301801260cd702803018001844d1e1c20028ce06806004007
  | 7, 4, 8 => 0x800a00c06004009a5c200280360c060043173cc2001801000350adcd802803018001842470800a0180107c000d5cf30800a00cc211c007082680280301801001c2002803064180002470800a00c370003d091c200280301800184fa70800a00c0699c00091c20028030181f0006170f82000c4901801001c210800a00c0600400708003018010002b999c200280301801002657
  | 7, 4, 9 => 0x80d502806004310d5c20028039ac060040073cc0a00c0600431135cf341c0a00c3b0040079a8200280301801001c3e0280301801000c970800a00c0600416001c203540a00c060c46170740a00c0600400015c0a00c06004001343a73600a0180100035091c0a2e803004000f4247414200280301801001c2000c060dc000ac2472780a00c0600400239c200280301800185297
  | 7, 4, 10 => 0xf82002803000610f5c203540a0c00600400702803018010004d3d9c2002803018019c000709c0a00c0600400239cf30800a4d0061040070800a00cc201854091c2002803018010026f70800a00c060066e091c3e03c03018010002e70800a00c06004009b5c2002a6c00c060040070a40a00c06004000c5cf3080c831c060040071380f00c010003d091cba00c06004000ac247
  | 7, 4, 11 => 0x827500c0600400091c3e08006004000d42b70800a00c0600454505c3e0800a00cc211c0073cc2002803018011b9c0a21c03018010c4247080030180100274091c0a05406004009cc2470800a00c0600672091c1d0800a00c060040570f820028010003d0d5c2002803004009c424702803018010c44d445c200d0033b80c004007028032f0060046e091c1d0280301801014247
  | 7, 4, 12 => 0x1380800c0600400091c2002803018019f4007080d50280342c01001c1d02803018010009270800a9f00301801001c2002803018019ec2470f820320c701801001c0002803018010005d60800a00c069e800091c3e02803018010c44d70800a00c0600679091c2002803018010027879dc200280301801001c200280357c010002479d8200280301801001c290800a00c06004317
  | 7, 4, 13 => 0x17002803018010004d70a40a00c0600400175c2002803018010143170a40a00c0600400261c2002803018019fc2470800a00cc20027e091c1d0f80a00c06004007
  | 8, 0, 0 => 0x800a81c03018010002480800a00c06004006c82480800a00c06000801842482702002803018010c42480800a00c0600400228cd8080030180195c000ac248000d10800a00c060040070800a00e83018010002480280301801104001342480800a00c0600400a082480800a00c0600400a042480800a00c01000310f42480828002803018010002480800a00c062c4010007880800a03c03018010c42480800a018010003d0d4248
  | 8, 0, 1 => 0x2002806000610d42470800a33803018010003180800301801000310ac2480800a01801000800d4248000200280301928004007080d5028030180c0040080800a00c06098010002480800a03c03018010007880800a00c0600400a102480800a00c062c4010020580800a00c060058f0002480800a00ca3004000f42480002002803018011080070800a00cc2018470002480800a00c06064010002485dc0a00c0600400134248
  | 8, 0, 2 => 0xf30800a00c060043170800a00c06004311842480280301801000351342480800a00d84018010002480800a00c06a1c010002482246d02803018010002480002002803019a20040070f82002803308060040080808902803018010c42480800a00c0600400a182480800a75003018001842482702002803018010007880f82002803018010000580800a00c062bc010002480800a00c06a14010002480800a00c0600514000248
  | 8, 0, 3 => 0x800a00c060043f0002480800a00c068b0010002480800a00c06004000ac8e83cc2002803018010002e80800aa2003018010002480740a00c060042c0002480002002803004000f42470800a00c060048f000248080340280301801000be85c43e0800a00c0600400808003018010002b6ac2480800a3380328c060040080740a00c06004001342480806402803018590002480800a00c06004f20002480800328c06004000ac248
  | 8, 0, 4 => 0x800a00ccc0180c0002485dc0a00c15018010002480800a00c06004004bc2480800a00c06004001348e80293400c0600400134248a282002803018010002480800a00c06004008202480800a00c06005650c42480800a00c060040018478808003018010002b9582480800a00c0603001000cd80800a00c0600400a24248080890280301801000788082313540a00c06004008080c83540a00c0600400841c0a00c060ec01000248
  | 8, 0, 5 => 0x800a00c06004470008e80800a00c0600400a342480800a00e8c018010002483cc2002803018011640080800a24c03004000f42480800a03c0301800184248080d502803019680040080800a00cc7018010002480800a33803018010c424800020028ce00c06004007080d502803018380040080002000c06004000ac2470828b02803018010002480800a00c06001321842480800a19403018010002480800a00c060042c0008e8
  | 8, 0, 6 => 0x800a24cce00c060040082702002806004000d42480809300c06004000ac248080d502803018011040080800a00c060068f000248080c80280301801000cd80800a03c06004000d42480800a00c0600400a382483cc2002803018010003d80800a00c06004002282480f82002803018010005082702002803018001842480800a00c06004008c0248000200281a01801000247000d502803018010004d70800a00cc200400140248
  | 8, 0, 7 => 0x800a00e94018010002483cc2002803018010008080800a00e93018010002480800aa4803018010002480800a00c060e001000cd80806402803018010c42480800aa44030180100024800020028030192e0040075dc203540a00c06004008074200280301801000fe80800a00c0c004470002480800352006004000ac2483444e0800a00c060040080800a00c06004003242480800a00d18018010002480800a00c0600400a40248
  | 8, 0, 8 => 0x800a00c060a0010002480800a00c06030010002480800a00c0659400184248074203540a00c06004008a58200280301801000248080d5028030180107c008000f30800a01801000357080d502803018010003580800a01801000610d42480806402803018010007880800a19403018012182480800f00c06004000b8248000200280323001000247a542002803004000f42480000a00c0600400134cd7000f30800a00c06000617
  | 8, 0, 9 => 0x80d50293400c060040080f82002803018010002e80829902803018010002480800a01801594000d42480800a00c06006980002480800a24c03230010002480280301801000311342480800a33803018001842480800a00c0600400a5c2480003e0800a00c060043170002002803004000f48e71382002803004000f42480800a00c01000980f42480002002803018370002475dc200280301801000cd8081ea0280301800184248
  | 8, 0, 10 => 0x800a33803018010009880800a00c06004502002480829c02803018010002480800a00c06004000d4cd80800301801000980ac2480800a00c06a6c010002480829a00c06004000ac2480800a00c06004002182480803400c06030010002480280328c06004001342480800a33806004000d42480800a00c4901801000248080d502803018010005b80808900c06004000b82480002019003018590002473cc2002803018b1004008
  | 8, 0, 11 => 0xf820028030180116400808064028030180018424800020028030188b0002473cc200280f00c060040080800a77803018010002480829f0280301801000248080d5028030183b0040080823102803018010002480800a00cc7018010008e8080c8028030180100024802803018010004da78248074200280301801000cd80002000c06004000ac8e70800a00c06a74010002480000a2e803018010002471382000c06004000ac248
  | 8, 0, 12 => 0x3600a00c06004002282480019b0800a00c06004007080343540a00c060040080004e03c03018010002470000a00c06004001342470800a19403030010002480f82002803018010003d80800a4d00301801000cd808089028030bc010002480800a00c060b0002002483cc9c0800a00c060040080800a00c060e0010002480800a00cc2004000f42480800a00c06004313a02480800a00c06004002288e80800a00ea0018010c4248
  | 8, 0, 13 => 0x800a00c06004001b82483cc202240a00c060040080800a00c060043113424841c2002803018010007880800a33803308060040080800330806004000ac2480800a00c060ec01000cd80800a00cc201801000f681909e0280301801000248000200280328c01140247000205c00a00c060040070800a00c06004310ac2480800a28803018010002480800a00c0600400a842480806402806004000d42480800a00c2301801000248
  | 8, 0, 14 => 0x2803018010004d56c2480800a00c06004470c42480002038c0a00c060040070800a00c06004007f42480800a00c06004000ac7880800a00c06006a30002480002002803018011280070289300c06004001342480800a00c06004002042480800a00c0600400a882480003e0800a00c060006175dc2002803018010002480800a00c060042c0c4248000200280301801000d670800a00c0600400844248000600280301801000247
  | 8, 0, 15 => 0x800a31c06004002282480800a00c06008010002480742002803018010002480742002803064010002480800a00c06004000d42480800a00c060042c0007880800a00c0600400aa0248000200280301801000ea70800a00c0600400a9c248082a602803018010002480003e0800a018010003570800a00c060042e2002480800aa9403018010002480800a00c06030010008e80800a00c06006a40002480800a00c0600400798248
  | 8, 1, 0 => 0x800a00c06ab001000248aac2002803018010002480800a00c06658010002480f82002803018b100400841c2002803018001842480800a00d6f018010002480800a00c06004001d42480806400c06004590002480800a00d2b004000f42480800a00d8331c060040080800a00c06004003b4248aa82002803018010002480800a33803018010005080800a00c06000617a4248080d50280328c060040080800aaa40301801000248
  | 8, 1, 1 => 0x3cc201900a00c060040080800a00c010003d4a82480800a00c060e0010008e80800a00c060048b0002483602002803018010002480002000c49018010002470800a00c06ab80100024841c2002806004000d42480800a00c0600400ab42480800a00c06004000c4cd80002002803018af0040070800a00c06000610ac2480800a4d003018010002480800a5640301801000248080c802803018010008e80f80a03c0301801000248
  | 8, 1, 2 => 0x800a00c0611c001842480f82002803018011080080800a84003018010002480800a00c063a4010002485dc1d02803018010002480002002803004310f42470800a00c060b0001842482703e0800a00c060040080000a00c06004001348e70800a00ca301801000cd80800a01801000350ac2483443e0800a00c060040080800a70cce00c060040080800a00c15018010007880800a00c06000611342480800a00c0600400abc248
  | 8, 1, 3 => 0x2000c06004310ac2470002028803018010002470002002803004000f47875dc2002803018010008e80cc2002803018010002480002002803018004c86170800a00c0600400540248080d50289300c060040080002002803018010012f70800a018010b0000d424808003018010002b51c2480800a00c06004410008e80800a00eb0018010002480800a00db4018010c42480800a00c010002e0f42480800a0180100035134248
  | 8, 1, 4 => 0x808902803018010b8248080c8028c7018010002480800a00c060048a0c42480002002803330060002470f82002803004000f42480280330806004001342480800a00c01164000f42480800301ab2004000ac2480800a33803018010002e808003018010002e0ac248ac42002803018010002480800a05406004410002480800a00cc7018010c424800020028ce00c060043170f8202240a00c060040080800a0180111c000d4248
  | 8, 1, 5 => 0x800a24c0301801000cd80800a00c06450001842480800aacc03018010002480f82002803018015940081380a00c15018010002480742002803018010008e80800a00c060040052c2480809328803018010002480800a00c062c401200248080650e403018010002480800a00d83018010002480800a00c15018001842480800a00c06004000d4fa80002000c06004000ac7870800a19403018010007880800a00c0600657000248
  | 8, 1, 6 => 0x800a31c06004410002480806902803018010002480800a00ca3018010002480002002803000610f42470800a00c01000800f42480800a4d003018010008e80800a33803018010003d80800a00eb401801000248080d502803018001842480800a33803018010015280f820028ce00c060040080800a05406004000d42480f82000c06004000ac2480800a00c06004002287880800a00c06004000c42480800301801164000ac248
  | 8, 1, 7 => 0x800a00c06adc010002480800a33803018010008083cc2002803018010004d80800301801000800ac24800020028010003d0d42470800a00c06030010c4248138203540a00c060040080800a00eb601801000248028030180100050134248ad42002803018010002480800a00db4018001842480800a24c0301801000e783cc2002803018010002b8080d502806004000d42480800a00c06004006242480800a00c0600400a78248
  | 8, 1, 8 => 0x20028ce018010003570803402803018010008e80002001801000350ac2470800a19406004000d4248080d302803018010002483cc20028030180111c0080800a00c0600400ae02480002002803308470002470800a8d403018010002480002002803064010002473cc2002803018010b00080800a6d006004000d42480800a00cc70180018424800020028ce00c060006170800a19403018001842480f8201900a00c06004008
  | 8, 1, 9 => 0x8003018b1004000ac2480803402803030010002480800a00c060e0010c42480800a00d48018010002480800a24c0301801000248082ba3540a00c060040080800a00c061040020024808003018010002bae42480800a00c06004003482480800a00c06004004c86180800a00c0600400260cd8080033084901801000248080c802803018010c42480800a00c060040092c2480800a00cb1004000f42480800a31c06004000d4248
  | 8, 1, 10 => 0x800a00cc201801000cd80800a00c06004003b43180800a00c06030001842480002002803018012182470800a03cce00c060040080800a00c060e0010007880002022403018010b82470800a00c06004000c48e80800a00c060006183024800020320c7018010002470800aaec030180100024802803018010002e1342480000a00c060043113424700107028030ec010002470800a00c060040056c2480800a00ccc01801000248
  | 8, 1, 11 => 0x28030180116400134248270200281a018010002480800a0180c004000d4248a542002803018010002480800a00c01000610f42480800a00c07018010002480800a00c06004003582e80002002803018010008170002002934018410002470808902803004000f42480800a00c060046c0002485dc2002803018010c424827020028ce00c060040080800a00c010003daf0248000200285a018010002470800a00c06004da000248
  | 8, 1, 12 => 0x200280301801000ed700020028b900c060040070002002803018010014d73cc200280331c060040080800a00c0600400af82480800a33803018010006180742002803018010c4248080c802803018001842480808900c06004000ac2480800a00c063b80c00400802803018010003d1342485dc2002803018010007880800a01838004410002480f82002803018010002b80f80a00c06004001342480800a01801002bd0d4248
  | 8, 1, 13 => 0x800a33803018015940088803e0800a00c060040080000a00c06000611342470800a4d003018010c4248000200295900c060040070003e0280f00c060040070f820028030180111c0081bc2002803018010002480800a00c065a0001842480800a00c0600400140cd80800a00ebf01801000248080c802806004000d42480800a00c063b8010002480002002803018010007570800a00c06004ed0c42480002002803018011b8247
  | 8, 1, 14 => 0x800a01801104000d42485c42002803018010002480800a00c0600400b08248080d502803018010002e8082ba02803018010002480800a00cc2018010002487442002803018010002480800a00c060040045c2480800a00c0600400b042480000a01801000351342470800a00c06004000142480800a00c06104001842480742002003018010002480800a01968004000d4248270200280301801001fb808003018010002bb00248
  | 8, 1, 15 => 0x800a00c06004001402480742002806004000d42480800a00c060006144c248b142002803018010002480740a00c0600400260248080d502803018011640080002002803018010c4cd7074200280301800184248082c402803018010002480800a00c06000610d424808064028ce00c060040083cc20028030180c0040080800a00c063b0010002480800a0e403018010002480800a1940301801001248b0c200280301801000248
  | 8, 2, 0 => 0x80d502803b24060040080800a4d006004000d42480f8200280331c060040082a42002803018010002480800a00c0600400b202480800a00c06006c7000248080d502ac600c060040080293437403018010002483cc203200a00c060040080800a00c06004002608e80800a19403308010002480800a00c06004009f82480800a4d003018001842480f820028036d006004008000200280360c060040072700a00c0600400134248
  | 8, 2, 1 => 0x800a00cc2018010008e802803018010004db30248080340280301800184248000203540a018010003570800a0183b004000d42480800a00c1a01801000248000f302803018010004d70800a70c03018010002480800a00c06004002014a80800a00c0600400b2c2480800a00ca3018010c42480800a00c06004000f4cd80800a00c064ac01000248000203540a00c06000617b282002803018010002480800a00c060ec00184248
  | 8, 2, 2 => 0xf820028030180c0040080800a00c06004002482480800a00c060040074c24808170028ce00c060040080002002806004000d4cd70000a00c0600400135117028ce00c06004001342480803402806004000d42480002002803018010c4247000200280301800184cd73cd770800a00c0600400841c20028ce00c060040080800a00cc2018011b82480280301801594001342480800a00ca3018010007880800a00c06004004a8248
  | 8, 2, 3 => 0x3cc200293400c060040080805c02803018010002480800a00c0600400b38248082cd02803018010002481900a00c06004001342480800a00c06004001408e80800a338030180111c0080002002003018010002476b02000c06004000ac2480800a33803018011280080000a21c0301801000247344203540a00c060040080808900c06030010002483cc1d0800a00c06004008080d50280f00c060040080800a33803018010004d8
  | 8, 2, 4 => 0x80d5028ce00c060040080800a00c06006cf0002480800a00c06004980c42480800a75003018010002480f8200280308c060040080000a37403018010002470003e02803018010004d7270200280301801000cd80800a03c0301801000cd80f8203200a00c060040080800a24c03018010007880800a00c06004003942480800aaec03018010c42480800a00c06004470011c8000290800a00c060040070800a00c06004000f4248
  | 8, 2, 5 => 0x7442002803018010c42480800a00c06004004c82483cc2002803018010003180743e0800a00c060040080002002803018010000570800a3380331c060040080800a194ce00c060040080800a00c010008a0f4248080db02803018010002480743e02803018010002480800a00c38004001402480800a00c06004004b02480002002803018ee0040070002002803018013b43175dc3e0800a00c060040080002002803018010c48e7
  | 8, 2, 6 => 0x800a00c0600431b202480800a19403018370002481382002806004000d42480800a00c06004500c42480002002806004000d4fa71382002803018001842480800a00c06004002008e8080640280301801000cd8028030180111c001342480f8200293400c060040080000a00cbc018010002472702002803018010002480f820028030180100075808003018010008a0ac248082d002803018010002480800a00cc2018010c4248
  | 8, 2, 7 => 0x3cc2002803018010009880800a00c0600400134cd80002002803018010009270280331c06004001342480800a42003018010002480800a3380301968004008080d502803018010b00080800301838004000ac2480f8200280301801000318028036d00600400134248000204800a00c060040070800a00c0600400b48248080d502803018010002b8b442002803018010002480800a00c38004000f42480001d0280301801260247
  | 8, 2, 8 => 0x1d0f80a00c06004007081703200a00c060040083200a00c06004001342480817002803018010002480800a00c06004317402480800a00c060040067c248b4c2002803018010002483cc2002803308060040080800a00ca30040014024802803308bc018010002480800a00c0600447000cd80f82002803018010c42480003e0800a00c06004007000000a40a00c060040060800a00c064b8380040080800a00c06004001848e8
  | 8, 2, 9 => 0x800a00cc701801000cd80800a00c0600447000248
  | 9, 0, 0 => 0x742002803018010002480800a00c06004000d42485dc2002803018010002480000a00c06004001342470800a00c060e001000248080c802803018010002480800a00c06030010002480800a00c06004002282480800a00cc70180100024800020028ce00c060040070002000c06004000ac2470800a19403018010002480800a00db4018010002480002002803004000f4247080d502803018010002480800a00c1501801000248
  | 9, 0, 1 => 0xf30800a00c060040072702002803018010002480800a00c06004000f42480f82002803018010002480002002803018010c42470800a00c06004001402480800a00cc2018010002480002002803018010008e70800a00c06004002602480800a24c03018010002480002002803018010002470800a00ca3018010002480800a00c06004000c4248000200280301801000cd70800a00c060ec010002480800a4d00301801000248
  | 9, 0, 2 => 0x800a00c06004470002480800a00c06004001342480003e0800a00c060040070800a00c0600565000248
  | 10, 0, 0 => 0x200280301801000247
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfaaff17f93e2faaff17f93e2d7afc77cb7ced7afc77cb7cfb175cfeafffff175cfe000061fff588fada11fff588fada0afaaff17f93e2faaff17f93e2d7afc77cb7ced7afc768000c173b5ef9b6bdd73b5ef9b6bfb8bae7f57ffff8bae7f57ffff
  | 0, 1 => 0xfffac4540000fffac454000057afc77cb7ced7afc77cb68ebffff3bfffe77ffff3b5000615eb508f2da115eb508f2da0a5ced7be6daf75ced7be692fafffd623ffe847ffd623ffe82abd7e3be5be76bd7e3be5b475fff588fffa11fff588fffa0a
  | 0, 2 => 0xc5d73fabffffc5d73fabfd1d2e76bdf36d7bae76bdf3497d7eabfc5500003eabfc5500000b9daf7cdb5eeb9daf7cd25f5faaff17f93e2faaff15400002e76bdf36d7bae76bdf3497d7eabfc5fe4f8beabfc5da4b8ab9daf7cdb5eeb9daf7880030
  | 0, 3 => 0x5ced7be6daf75ce84066d81462eb9fd5ffffe2eb9fd5ffffffffffffffffffffffffffffe745180a80000745180ffffcfaf5f8ef96f9daf5f8ef96d1d7d57f8bb49717d57f8bb49716bd7e3be5be76bd7e3be5be7cb9daf7cdb5eeb9daf7cdb5fd
  | 0, 4 => 0xffffced40000ffffced4000857afc77cb7ced7ad423cb68a966f5d59adba966f5d59adb8ffffffffffffe000000000020faaff17f93e2faaff15400007fffffffffffffffffffc9fd7fffffffffffffffffffe4febffffffa80001ffffffa80010
  | 0, 5 => 0xaf5f8ef96f9daf5f8ef96f9f62e90215fe8462e90215fe82bffffffdb6bdfeabfc5da4bcab9daf7880000b9daf788001000053b8002f700053b8002faffffffffffffff77fdea000c3ffffffffffffffffff5000615ebf1df2df3b5ebf1df2df3e
  | 0, 6 => 0x5ced7be6daf75ced7be6dafefffffffffffffffd623ffe8a815403a01b07415403a01b075ffff9dffff3bffff9dffff3effffffffffffffffffff93fafffffffb6d7bffffffea000c0e8a301500000e8a301500001f55fe2ff27c5f55fe2ff27c5
  | 0, 7 => 0xffffffffffff5ced7bc400187fffffffffffffffffea000c14281c41a41894281c41a4183fff588fada11fff588fada0aaf5f8ed00000af5f8ed000087ffffffeb7ce8000000000083ffeb11fff423ffeb11fff415541f00f20701541f00f20704
  | 0, 8 => 0xc4d0ae04a950c4d0ae04a9e7d57f8aa360efd57f8aa360abffffffffffffeabfc5fe4fcaabe0ff0df8feabe0ff0df8fbffffffffffffffffffd400182e76bdf36d7bae76bde2000c162b5c59a4b8962b5c59a4b8bffffffedb5efffffffa80030
  | 0, 9 => 0x5ced7be6daf75ced7be692fafffffffffe847ffffffffe868000000affffc000000afffdf5ebf1df2df3b5ebf1df2da3affffffd40000feeffbd400082e76bdf36d7bac56b8b349797ffeb11fff423ffeb11fff415f55fe2ff27c5f55fe2ff27c5
  | 0, 10 => 0x95774ead6f9d95774ead6f9f62eb9fd5ffffe2eb9fd5c9fd7ffffffffffffffffff5000618bae7f57ffff8bae7f57ffff3f78ced46c1d3f78ced46c1d7d57f8bfc9f17d57f8bb49717bf7effefffffaa3ec5ee4fcb0aae1d52df3b0aae1d52df3e
  | 0, 11 => 0xffffffffffffffffffffffffe0439895c9f160439895c9f14000000000000000000afff9fffffffffffffffffffffffffc5d73fabffffc5d2042bfd157d57f8bfc9f17d57f8bfc9f1573a1019b600173a1019b60115ebf1df2df3b5ebf1df2da3a
  | 0, 12 => 0xffffffd40295ffffffd400187ffffffffffffffd623ffe8abffffffffffffffffffffffffffffffffffffffffffffffff5ced7be6daf75ce84066d8147fffffea360effffffea000c28c4a106494228c4a10649405fffffffffa11fffffffffa1a
  | 0, 13 => 0xfffffff6daf7fffffff6dafee2eb9fd5ffffe2eb9fd5fffffffffff500003ffffff500020b9daf7cdb5eeb9daf7cdb5fdffffffffffffffffffff93faffffffea017bffffffea017d7ffffffffffffffffffffffffffffffa805efffffffa80030
  | 0, 14 => 0xffffffffffffffffffd400187fffffffffffffffffeb483c4000000000000000000afff9fffffffffffffffffffed25f5fffac47ffd08fffac47ffd0562eb9fd5ffffe2eb9fd5fffffffffff500003ffffff5000218bae7f57ffff8bae7f57ffff
  | 0, 15 => 0x2b93e20000002bffe7ff77fdffedfbff77fdffc9fd6bd7e3b4a418abd7e3b4a41a3fff588fffa11fff588fffa0affffffffffffffffffd400187fffffffffffffffffea000c3ffffff51b077ffffff51b0755ebf1df2df3a000000000020
  | 1, 0 => 0xffffffd40000ffffffd4000862eb9fd5ffffe2eb9fd5ffffffffffff5be77fffffff5b475541f00f20701541f00f20704ffffffffff9dfffffffffd1d57afc77cb7ced7afc77cb7cfb175cfeafffff021cc4ae4fca898a7745b5ee898a7745b5fd
  | 1, 1 => 0x5ced7be692e25ced7be692eaae76bdf36d7b8000000000083175cfe000003175cfe0000215ebf1df2df3b5ebf1df2df3e5ced7be6daf75ced7be6dafee0439895c9f160439895c9f17ffffffffffffffffffffffff8bae7f57ffff8ba40857fa2a
  | 1, 2 => 0xfffffffffffffffffffffd1d7ffffffffffffffffabffffbf175cfe8b6bdf175cfe000061ffffffffffffffffffff27f5ffffffffffffffffffffffffffffffffffffe2eb9fc0000c2bd7e3be5be76bd7e3be5be7dffffffffffffffffffffffff
  | 1, 3 => 0xffffffffffffffffffffffffffffffea00007fffffea00043ffffffffffffffffff500061ffffffedb5efffffffedb5fdfffffffffffffaaff17f93f2fffffffffffffffffffeb7cfabd7e3be5be76bd7e3b4000618bae7f0000018bae7f000010
  | 1, 4 => 0xaf5f8ef96f9daf5f8ef96d1d79d97a8fdab579d97a8fdab0ffffffffffffffffffffe4febf55fe2ff27c5f55fe2ff27c5efdfbffbffffefdfbffbfffffffd623ffe847ffd623ffe82bfffffffffffffffffffff475fffffffffffffffffffa0734
  | 1, 5 => 0xaf5f8ef96f9daa0f807903927d57fdffc9fbfd57f8bfc9f94000000000000000000000b8bffffffffffffffffffffffffffffffd40000faaff15400007f77fdffedfbff77fdea000c3ffffff51b077ffffff51b0740aa01d00d83a0aa01d000030
  | 1, 6 => 0xfffffffffffffffffffffd1d354458a94831354458a9483068c4a106494228c4a1065b414000a770005ee000a770005f50c4d0ae04a950c4d0ae04a9e7fffffffffffffffffea000c377fdffbfffff77fdffbfffffffffffffffffffffffffffff
  | 1, 7 => 0x5ced7be6daf75ced7be692faffffe77fffce8000000000083ffffffffffffffffff500061ffffffa80001ffffffa80010ffffffffffffffffffff91187fffffea00007fffffea00043ffffffffffffeabfc5fe4fcbfffffffadf3bfffffffa0734
  | 1, 8 => 0xfaaac07f9100faaac07f91007ffffffeb7cefffffffeb68eb175cfeafffff175cfeaffffffddff7ffb7effddff7a80030faaacaff9115faaacaff91187fffffffffffffffffffffffe990a2a652456990a2a6524700aaa6a00ddd40aaa6a00ddcf
  | 1, 9 => 0xefdfbffbffffefdfbfd000187ffffffffffffd57f8bfc9f97175cfeaffffc000000000041fffffffffffffffffffffffffeeffbffdbf700000000001062eb9fd5ffffe2eb9fd5ffffc000000000000000000000001ffffeaffffd5ffffeaffffcf
  | 1, 10 => 0x5ced7be6daf75ced7be6dafeffffffffffffe2e90215fe8abffffffffffffffeb11fff455cfaf7f77ffff462508324a22fffacefffd1dfffacefffd1d02a80200360402a802003602bfffffffffffffffffffff475fffffffffffe745180a80020
  | 1, 11 => 0xaf5f8ef96f9d0000000000107ffffffeb7cefffd623eb68abfbbfef500003fbbfef500021f55fe2ff27c5f55fe2ff27c5fffff57fffeafffff57fffe7ffffffffffffae7420336c0a3ffffffffffffffeb11fff455ffffffff27c5ffffffff27d5
  | 1, 12 => 0xffffffffffff0000000000102e76bdf36d7bae76bdf36d7f7ffffffffffff021cc4ae4fcbfffffffffffff55fe2ff27e5ffffceffff9dfffac47ffd1500000004928400000015fff3fffffffffffffeabfc5fe4fcbfffffffffffffff5eafffaeb
  | 1, 13 => 0xffffffffffff50a0400690107fffffffffffd7ad423cb68abfffffffffffce8a301500041bbfeffdfffffbbfeffdfffffffffffd42408ffffffd424097fffffffffffa850388348385fbb7efdb6bddfbb7efdb6bfa305080880000305080880000
  | 1, 14 => 0xfffffffffffffffff57ffff7ffffffffffff8000000000082bd7e3be5be76a83e01400041ffffffffffffffffffffffff000000000000ffffffffffeffffd623ffe842e7420336c0200014ee000bdc0014ee000061ffffffa80001ffffffa805d5
  | 1, 15 => 0xaf5f8ef96f9daf5f8ef96f9f7fffffffffff800000000008173b5ef9b6bdd73b5ef9b6bfa00000057b7ee00000057b7edefdfbffbffff00000000001002a80740360e8000000000083fbbfefff6fdfeabfc5fe4fca745180a80000745180a80000
  | 2, 0 => 0xfffffffd6f9dfffffffd6f9f6effbff7ffffec57b8b7c9f97ffffffffffffffffff500061fffffffadf3bffffffa80030af5fbff96fffaf5fbff96fffffffffea01717fffffea01757bf7effe5be77175cfe000060000000000000000015000010
  | 2, 1 => 0xaf5f8ef04a95af5f8ed000180000000000001d14603ffff3fffffff5a418bffffff5a41a38bae7f57fffe898a77000030af5f8ef96f9daf5f8ef96f9f00000015ffff80000015fe8ab175cfeaffffc000000000041fddff7edb5effddff7edb5fd
  | 2, 2 => 0x5500e806c1d05500e806c1d0000000000002af83fc37e36c00000000000015403a01b035cfaf7f77ffffcfaf7f77ffff8112040925088112040925012e76bdf36d7ba2629dc0000c0000000affffc0000000000415ebf1df2df3b462508324a22
  | 2, 3 => 0x3a28c05400003f78ced46c0d2e76bdf36d7bae76bdf36d7f573b5ef9b6bdc000000000040189a15c0952a000000000020ffffffffffffefda847bfd157ffffffb6d7bfffd623b6c0a3ffffffffffffeabfc55000415ebf1df2df3b5ebf1df2df3e
  | 2, 4 => 0x5ced7be6daeefffd623ffe847ffffffffff7f175cfeaffffe044810249445fffffffffffe000000000020fffffffffffffffffffffd1d73ebdfddffff8000000000083ffffffffffffffffd5ffffdffffffffffffffff588fffa2a
  | 2, 5 => 0x53b8002eaffffffffffffd507c03c81c911314ee8b6bdd1300008b60500aaa7f00ddfe0aaa7f00ddff5ced7be6daf75ced7be6dafea850388348312850388348307fffffffffffc000000000041ffffffffffff5ebf1da00030
  | 2, 6 => 0xaf5f8ef96f9d0000000000100000000000007ffffffeb7c7bffffd5ffffabffffd5ffff9ffddff7ffb7effddff7ffb7fdffffffffffffa312841925117fffffffffffd189420c9288bfffffffffffc15403a0000618bae7f57ffff810e62000020
  | 2, 7 => 0xffffffffffff58ad716692f2d7afc77cb7ce8000000000083ffff3bfffe77eabf01fe4e48b9daf7cdb5eeb15ae2cd25e5fffac47ffd08fffac47ffd053f76fdfb6d7b9d14602a00083ffffffffffff020800ae44400000000000000aa01d00d81a
  | 2, 8 => 0x50a80029500050a80029a0000000000007f77fdffedf76fdff3bf5be74e8a3015000410aae1d52df3a000000000020fffff57fffeafffff57fffe7ffffe77fffcefd55603fc8883fffffffffffc000000000041fffffffffffffff588fffa2a
  | 2, 9 => 0xfffac47ffd08ffffceffff8f57afc77cb68457afc77cb6868000000000003175cfeafffbf5ebf1df2df3b5ebf1df2df3e3a2dfbd402f73a2dfbd402faa2629dd16d7b8000000000083ffeb3bfff4740000000000415ebf7ff2dfff5ebf7ff2dfff
  | 2, 10 => 0x5ced7be6daf750a071069070fffffffb6d7bd7afc768000c3ffffffffffffffeb11fff455dfbf7ff7ffff5eb508f2da2a000000000000a312843bffe780000000000002a8074036068000000affffc000000afffde204080080000204080080000
  | 2, 11 => 0xbf7fcefd6f9dbf7fcefd6f9f57afc77cb7ced7afc77cb7cfbbf7effeffffea83e01e40e48000a770005ee0000000000200000002bfd080000002bfd052850388348312850388348307ffffffffffffffeb11500040bbfaffcdfdfe000000000020
  | 2, 12 => 0xfffac47ffd08fffac47ffd051d14602a00001d14602a00003ffffffffffff175cfeafffff0aae1d52df3b0aa40852da2aa7528e996d1da7528e996d1d2e76bdf36d7bae76bdf36d7f6bd6a3be5b476bd6a3be5b4740000000000014ea51d32da1a
  | 2, 13 => 0xfffac47ffd08faaac07f91002e76bdf36d7bae76bdf36d7f7fbbfefff6fdffbbfefff6ffbfffffffffffffff588fada2afffffffffffffffffffffd1d7d57f8bfc9f17d57f8bfc9f17ffeb11fff423ffeb11500001fffffffffffeb9daf7cdb5fd
  | 2, 14 => 0xffffffff93e2ffffffff93ead7afc77cb7ced7afc77cb7cfbfffffffffffc880200400041ffffffffffff000e00520724000000000000ffffffffffefae76bdf36d7bae76bdf36d7f7ffffffffffffffffffffffffffffffffffffffffeaffffef
  | 2, 15 => 0x7ffffffffffffd57f8aa00083175cfeafffff175cfeaffffffffffffffffffffffffada3ac5d73fabffff408031029070d7afc77cb7ce8000000000083ffffff500003ffffffffffbe000000000000000000000000
  | 3, 0 => 0xfaaff17f93e2faaff17f93e2fffd623ffe847ffd623ffe82beabfef500003eabfef500021fddff7ffb7effddff7ffb7fdfffffffffffffaaac07f911000029dc0017b80029dc0017d7ffff3bf5be77ffeb11500041fffffffffffffff588fffa2a
  | 3, 1 => 0x5ced4ae6da955ced4ae6da9e77efc77dffcee2e90215fe8a94281c41a41894281c41a4182000a770005ee000a620005e5c5d73fabffff0000000000106effbff7ffffeeffbff7ffffc0000000000000000000000000aa01d00d83a0aa01d00d83a
  | 3, 2 => 0xfffffffffffffffac47ffd157ffd623ffe8457ad423cb682bffeb11fff5abffeb11fff597bbfeffdfffff8ba40857fa2affffffffffff0000000000107fffffffffff808802001208973b5ef9b6bdd73b5ef9b6071fff588fffa11fff588fffa0a
  | 3, 3 => 0xc5d73fab93e2c5d73fab93ea80029dc0017b80029dc0017d6bd7e3be5be76bd7e11e5be5dfff59dfffa3bfff588fffa2afffffffd6f9dffffffd400187fffffffffffa850388348387fffffffffffffbbfeffe4fea00000000000000000057ffcf
  | 3, 4 => 0xfffac47ffd08fffac47ffd057fffffffffffa8503883483840000c40001880014ee000babffffffffffff462508324a22ffffffffffffffffffdd251900000000000057afc77cb7c7abd7e3be5be76bd7e3be5be7cb9daf7cdb5ee305080880020
  | 3, 5 => 0xc5d73fabffffc5d73fabffffeeffbff7ffffeefd2237fe8a973b5ef9b6bdd4281c41a41c3ffffffa805efffffffa805f500053b80000000053b80000857afc77cb7ce86240030240a3ffeb11fff423ffeb11fff4155ebf1df2df3b541f00f20724
  | 3, 6 => 0xfffac47ffd08fffac47d6d057fffffffffffe2eb9a95fffbfeeffd5fedfabeeffd5fedf8fffffffffffff5ebf1df2df3effffffffffff0000000000100000000000000000000000003ffffffffffffffffd5fff455fff588fffa11fff588fffa0a
  | 3, 7 => 0xffffffd40000fffffff6daeeffffffffffffae76bdf36c0e173b5ef9b6bdd73b5ef9b6bfbfffffffa0701fffffffa0714000000000000000000006c057ffffffeb6847ffffffeb686bfbbfefff6fdea83e01e40e48fddbf7edb5ee000000000020
  | 3, 8 => 0xfffac47ffd08fffac47ffd051d14602a00001d14602a000029d5e3ae5be769d5e3ae5be7c00000057fffe00000057ffeffffffffffffffeeffbffdbfeffffffffffff8c14202200083eabfc5fe4f8beabfc5fe4f8bfffffffffffffff588fffa2a
  | 3, 9 => 0x50a07106906250a071069060ffffffea00007fffffea00043ffffff500003ffffff5000215ebf1df2df3a101a00c00524fffffffffffffffff57ffff7fffd623ffe847ffd622a00003fffffffffffffffffffe4feab9daf7cdb5ee89800045b028
  | 3, 10 => 0xffffffffffefd189420c928453a9474cb686800000000000015403aafffbff77feaff6fd5f77feaff6fc7a20280190100a202801901007d57f8bffffffd57f8bfc9f97ffffff500003ffffff500020745180a80000745180a80000
  | 3, 11 => 0x55f07f86fc7f55f07f86fc7dff77fdffedfbff77fdffedff7ffffffffffabffffffffffbffffffffffffe0000005727e5faaff17f93e2faaff17f93e2fffd623ffe847ffd623ffe8280014ee000bdc0014ee000beb4ea51d32da3b4ea51d32da3a
  | 3, 12 => 0xfffffffffffffffff57ffff7fd57f8bfc9f160439895c9f1573b5ef9b6bdd62a1019a40418bae1d57ff3b8ba40857fa2afffffffd6d08fffffffd6d0d7ffffffffffffddffabfdbf9ffffffffffffd73b5c59b6bdbffffffff2201ffffffff2210
  | 3, 13 => 0x4400a8048150000000000107ffd623ffe847ffd623ffe82bfffffffffffc15401001b054a9caf74db5eea9caf74db5fdaf5f8ef96f9daf5f8ef96f9f7ffd623ffe847ffd623ffe82a8c4a106494228c4a10649405ffffffa80001ffffffa80010
  | 3, 14 => 0xfaaff17f93e2faaff17f93e28000000000007ffffffffff7c0000000000000014ee000baa189a15c0952a101a00c0052400053b8002f700053b8002fabd56f8bb49713d56f8bb497154281c41a41894281c41a4183462508324a1146250877ffcf
  | 3, 15 => 0x85570ea96f9d85570e8000187fffffea00007fffffea000400000c40001880000c4000183462508324a11462f7f324fd7fffffff6daf70000000000107ffffffffffffd57f8bfc9f97ffffffffffffffffffffffff5ebf1df2df3b5eb508f2da2a
  | 4, 0 => 0xfffffffffffffffffffffffff7efdffdfffff7efdffdfffff77fdffbffffc000000000041fffffffffffe8100620520e1af5f8ef96f9daf5f8ef96f9f7fffffffffffa850388200083aa3ec5ee4f8baa3ec5ee4f8a000000000001ffffffffffdf
  | 4, 1 => 0xfffffffffffffffff57ffff7fffffffffffffffd623ffe8abffffff749423ffffff74942546250820000146250820000000053b8002f700053b8002fa80029dc0014a80029dc0014d3fffffffffffffbab01ff6451e765ea3f6ad5e765ea3f6ac3
  | 4, 2 => 0xbb3ac45d2508bb3ac45d25017ffd623ffe847ffd623ffe82800000000000031342b812a39f55fe2ff27c5f55ff7ff27d500000000000044c53ba2daeefd57f8bfc9f17d57f8bfc9f17175cd4afffab175cd4afff9ffddff7ffb7effddff7ffb7fd
  | 4, 3 => 0xc5d73fabffff0000000000107d57f8bfc9f17d57f8bffff3ffffffffffffea82a01e40440000a770005ee000a770005f55ced4ae6da955ce84066d81457afc77cb7ced7afc77cb7cfbffffffffffffcecbd47ed5c78bae7f57ffff8bae6a57ffef
  | 4, 4 => 0xfffffffffffffaaff17f93f2ae76bdf36d7bac56b8a200083ffffffffffffeabfc5fe4fcbfffffffffffffff588fffa2afaaff17f93e2faaff17f93e2d189420c92845189420c9280b175cfeafffff175cfeafffffffffffffffffffffffedb5fd
  | 4, 5 => 0xfffac47d6d08fffac47d6d05000000000000000000116d737fffffffffffe044810249445bbfeffdfffffbbfeffdfffff00000000000005500e806c0d7fffffffffffff77f8bfedfb777fdffbfffff77fdffbfffff8bae7f57ffff8bae7f57ffff
  | 4, 6 => 0xffffffffffff080d006002927fffffffffffeefd2237fe8abfbbfefff6fdffbbfefff6ffab15ae2cd25c4b15ae2cd25c50000002bffff0000000000107fffffffffff800000049288bfffffffffffffffffffffffe0000000520c40000000520c1
  | 4, 7 => 0x5500e896d1d05500e896d1d7fffffffffff9d14602a00083fffffffffffebd6a11e5b455fffffffffffff55fe2ff27e5fffffffffffffffac47f91107fffffffffff9d14602a00080000000000000fde33b51b035fffffffadf3bf55fe2a80020
  | 4, 8 => 0xffffffffffff0005310002f2fffffffeb7cefffffffe81cd000000001b07400000001b054a140e20d20c4a140e20d20c1ffffffffdbf7ffffffff93faffffffffffffdd9d622e9288a8c4a106494228c4a106494057eff9da800017eff9da80010
  | 4, 9 => 0x2bffff0000002bfff7ffffffea00007fffffea0004377fdffbfffff77fdffbffffeb9daf7cdb5eeb9daf7cdb5fd00000a80001500000a8000182e76bdf36d7b8000000000083ffeb11fff423ffeb11fff415ffffffffffffffffffa80030
  | 4, 10 => 0xc5d73fabffffc5d73fabffff80029dc0017b80029dc0017d573b5ef9b6bdd73b5ef9b6bfbffffffffffffffffffa8003058ad7be692f758ad7be692fafffffffffffffd55603fc888377fdffbffffd73b5ef1000615ebf1df2df3b5ebf1df2df3e
  | 4, 11 => 0xfffffffffffffffffff6d81c2e76bdf36d7b86268560000c3fffffffffffc000000000041f55fe2ff27c5f55fe2ff27c5faaff17f93e2ffffffffffefff77fdffedfbff77f8bfedfb400000000000011002a0120315ebf1df2df3b0aa40852da2a
  | 4, 12 => 0x5ced7be6daf75ced7be6dafeffffffea017b8000000000083175cfeafffff020800ae4441ffffffffffff8bae7f5727f500000000000005553f806eeffd57f8bb49717d57f8bb49714000000000003bf7effefffbfffffffffffff0aa40852da2a
  | 4, 13 => 0xc5d73fabffff4085312292f29d14602a00001d14602a00003fffffffffffc000000000041fffffffffffffff588edb028ffffffffffffffffffd400187ffffffb6d7bfffffffb497d7175cfeaffffe001c00a40e49ffffffffffffffffeaffffef
  | 4, 14 => 0xffffffffffffffffffd69078ffffffffffffffffffffc88c3ffebd5fff5abffebd5fff596000a770005ee000a770005f5000000006c1d000000006c1562eb9fd5ffffe2eb9fd5ffffd4281c41a41894281c41a4183fffffffffffeb9daf7cd25f5
  | 4, 15 => 0xc5d73fabffffc5d73fabffff82228550254a82228550254f031342b812a5431342b000061ffffffffffffffffffff27f53a28c05400003a28c05400002e76bdf36d7bae76bdf36d7f7175cfeafffff175cfeaffffffffffffffffe000000000020
  | 5, 0 => 0x8d5f0ee96f9d8d5f0ee96f9f000000116d7b800000116d7b773bdefbf6fdf73bdefbf6ffb8bae7f57fffe898a7745b5fdefdfbffbffffefdfbffbffffc003801481c04003801481c1015403a01b07415403a01b075ffffeaffffd5ffffeaffffcf
  | 5, 1 => 0x5ced7be44a955ced7be44a9e3d5478ab48313d5478ab48304000000000000e8a301500001dfbf7ff2df3bdfbf7ff2df3effffffffffffffffffffffffffffffffffffffffffffffffe8c5efe649ffe8c5efe649fefffffffffffffffffffffffff
  | 5, 2 => 0xc5d73fa2daf7c5d73fa2dafeffffffffc8807fffffffc8843ffffff5a418bffffff5a41a3dfbf7ff7ffffdfbf7ff7ffffefdfbffbffffefdfbffbfffffd57f8bfc9f17d57f8bfc9f17fbbfeffe4f8bfbbfeffe4fabfffffffffffe000a770005f5
  | 5, 3 => 0xffffffffffffffffffffffff80000015ffff80000015fffbfffffffffffff77fdffbfffffffffffedb5efffffffedb5fdcddf3febffffcddf3febfffffd57fdffc9fbfd57fdffc9fd7ffff11fffe23ffff11fffe1dfffffffffffe189a15c0953c
  | 5, 4 => 0x50a57b8692f750a57b8692fafffffabffe847ffffabffe82bffffffffffffffffffffffff5ebf1df2df3a189a15c0953c58a84066900058a84066900000000000000028503883483050200c40a41890200c40a41837eff9dfadf3b7eff9dfadf3e
  | 5, 5 => 0x2f70000000002f2d7afc23cb7c457afc23cb7c3abd7e3be5be76155c3aa5be7dbbf488dffa11bbf488dffa0affffffffdbf7ffffffffdbfefffffffffffffffffffffffffffeb11fe4403ffeb11fe4400a140e20d20c4a140e20d20c1
  | 5, 6 => 0xd8af716f93e2d8af716f93e2fffffffb6d7bfffffffb6d7f7fffffffffffffffffffffffff55f80ff2701f55f80ff2704fffac476d800fffac476d8042e76bdf36d7bae76bdf36d7f7fffffffffffffffffff5be7dffffffffffffffffffffffff
  | 5, 7 => 0xffffffffffffffffffffffff8000000000000000000000003fffffffffffc15403a01b074a140800d2000a140800d2000faaff17f93e2faaff17f93e2ffffffffffffffffffffffffc0014c4000b880014c4000b8b0aa40852da110aa40852da0a
  | 5, 8 => 0x5ced7be6d8005ced7be6d80c7fffffea00007ffd622a00003fffffff40e03fffffff40e29fffffffffa11fffffffffa1afffffff692e2fffffff692ea82200540240a82200540240e3131ceeaf6fdf131ceeaf6ffa000a770005ee000a770005f5
  | 5, 9 => 0x80d00600280080d006002827fffffffffffa2629dd16d7f7fffffffff423fffffffff43400000052df3a00000052df2e2a08805000002a08805000007ffffffffff57ffffffffff7feabfc5fe4f8beaab01fe4400745180a80000745180a80000
  | 5, 10 => 0xfffffff44a95fffffff44a9e60410015c88060410015c8803ffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00ff00181a0f00ff00181a00787c73c31ce0787c73c31cfb034c5e0676bf034c5e000001ffe000000001ffe000000000f00ff07f83e0f00ff07f83e00787c73c31ce0787c7000000033b1a799694c33b1a799697b81a62f033b5f81a62f033b7f
  | 0, 1 => 0xfff000000000fff0000000000786043c31080786043c30003fffe38067633fffe380000001e0000f0c0001e0000f0c0000cec698018030cec698000007ff8003ffe007ff8003ffe0003c3e39e18e703c3e39e18001ffe000033801ffe000033800
  | 0, 2 => 0xc0d317819dafc0d317819c00067634f32d29867634f301203c03fc0000003c03fc000000019d8d3cc84a019d8d3cc0480f00ff00181a0f00ff0000000067634f30d21867634f301203c03fc19e0f83c03fc198090019d8d300300619d8d3000000
  | 0, 3 => 0xcec69e65a530ce00066580060698bc0ced7e06800c0ce0f7fffffe0676bffffffe0676fe7e59d0fcc4a07e59d0ffffff0f0f8e78639c0f0f8e0000007807f83301207807f833012003c3e380006303c3e3800067c19d8d300300619d8d300303d
  | 0, 4 => 0xffff8e000000ffff8e0000000787c73c31ce0780003c300000c71999899300c7199989905fffffffffffe000000000000f00ff07f83e0f00ff00000007fffffffffffffffffc0c0d03fffffe0676bffffffe060681ffffff000001ffffff000000
  | 0, 5 => 0xf030678618c0f030678619f60680000ce0060680000ce003ffffff99694fc03fc198090019d8d300000019d8d3000000000fff8003ff000fff8003fffe7fffc0ced7fe77fcc000003fffffe0676bffffffe0000001e1810f0c4201e1810f0c43c
  | 0, 6 => 0xc0c686642500c0c6866425e7ff800fffe01fff8003ffe0003fc03e01f07c3fc03e01f07fffff1cffff39ffff1cffff3effffffffffffffffffff83e07fffffc00c01ffffffc000000fcb3a1f98940fcb3a1f98901e00620ff0341e00620ff0340
  | 0, 7 => 0xffffffffffff0cec698000007fffffffffffffffffc000003c3c1c61e718fc3c1c61e7183ffe000f0c001ffe000f0c0000f0f8e0000000f0f8e0000007ffffffc31ce0000000000003fc0001ff8003fc0001ff8000001f00f00700001f00f00700
  | 0, 8 => 0xc0c086042100c0c0860421e7807f8003e0ff807f8003e0ffc37fdffe7fbfc03fc1fe0f81fe00fc0fc0f9fe00fc0fc0fefff317819daffff317800000067634f32d29867634c000000003181980900003181980901ffffffccb4a7ffffff000000
  | 0, 9 => 0xcec69e65a530cec698000007ffffffffe007ffffffffe000000001fffffc000001fffffe1e060cf0c3181e060cf0c000ffffff800000fceff9800000067634f32d2980063033012003f8001f9e0003f8001f9e000001fc0fc0780001fc0fc0780
  | 0, 10 => 0x3023660601cc3023660601df60698bc0ced7e0698bc0c0d03fffffe067ffffffffe00000181a00303380781a00303383d30dce7fe1e4f30dce7fe1e5ff807f83fc1f07807f833012033f7e7fe7feff003e41e60e8000060c00031800060c00033e
  | 0, 11 => 0xf0fee7e63dc0f0fee7e63df67918c00f0d867918c00f0d00000001f98940000001ffffffffe003fff807ffe003fff83dc0d317819dafc0d000019c007806303fc1207806303fc12003380019960003380019960001e1f1cf0c3181e1f1cf0c000
  | 0, 12 => 0xffffff80039cffffff8000007ffe34ffff29fff8003ffe003fc3ff9ff8ff3fc3ff9ff8ffdfff8d3fffca7fff8d3fffcbd0ce001e658030ce0006658007fffffc03e0fffffffc000003cc4e586696b3cc4e58669685ffffff033801ffffff033800
  | 0, 13 => 0xffffff801803ffffff80181e806183c00cc7806183c00ccffffcc5e000003ffcc5e00000019c003ccb00619c003ccb03dffffff8181acffffff8181a07fffffc001ffffffffc001f03ffcc5e0676bfffcc5e0676ffffffff0007ffffffff000000
  | 0, 14 => 0xfffc69819c03fffc698000007fffffc0ced7ffffffc0ce104000000000000000001ffffffffffff033b5fffffff0000000f00007e60000f00007e60000001830000c60001830000cf83fb1a60000003fb1a600000001800300300601800300303d
  | 0, 15 => 0x7f83e00000007ffffffe77fcffedf9fe77fcffc1f003c3e381e718c3c3e381e7183e1a000033801e1a000033800cfffff819daf0fefef8000007fefffc0ced7ff87ff0000003fffffe01f07ffffffe01f0001e1f1cf0c738000000000000
  | 1, 0 => 0xff0ffe000000ff0ffe00000060018b00c0d660018b00c0dfbffffffe18e73ffffffe1800001ff03f03f0601ff03f03f01ffffff819d8cffffff819c000787c73c31ce0007c33c01cfb034c5e0676bf000c4006068001800300300601800300303d
  | 1, 1 => 0xcec69e602400cec69e60240067634f32d298000000000003034c5ff98943034c5ff98900001f0cf00718001f0cf0073e00cc61e61a4300cc61e61a5ee0018800c0d060018800c0d03ffcc5ffff6bfffcc5ffff6ff81a00303380781a000033800
  | 1, 2 => 0xfff001fffc03fff001fffc007807fb3fc1f67807f83fc1f03034c5e00600f034c5e000001ffffffff3fdfffffffff07c0f0dff7ff9feff0dff7ff9fffffffffffffffe0698bc0000003c3e39e18e703c3e39e18e01ffffff033b5fffffff033b40
  | 1, 3 => 0xf0c687e62500f0c687e625e7ffe34c000007ffe34c000003fffffe00663ffffffe000001ffffffccb4a7ffffffccb4bdf00ff67f83ecf00ff07f83e07ffffffcffdffffffffc31cf83c3e380006303c3e3800000181a62f00000181a62f000000
  | 1, 4 => 0xf0f8e78639c0f0c0878600001f1f3cf1ce781f1f3cf1ce0fffffffff8ff3fffffffe0f800018c0fc04800018c0fc0480cfdf9ff9ffbfcfdf9ff9ffbff868003fce007868003fce003fffffe0676bffffffe067001ffffff033b5fffffff000300
  | 1, 5 => 0xf0f8e78639c000f807803807807ff3fc1fe7807f83fc1f00000001f98940000001f98fffe1bfef033b5fe1bfef033b7fffffff800000f00ff00000007e77fcc0ccd1fe77fcc000003fffffe01f07ffffffe01f07e1fe01f00f83e1fe01f000000
  | 1, 6 => 0xfffc69fffe53fffc69fffc0067ee4cfcff19e7ee4cfcff107cc4e586696b3cc4e5867f6fe001ffffcc7fe001ffffcc7fffc1c1861c630fc1c1861c63e7fffffc0ce01ffffffc00000333fdff9f7fff33fdff9f7fffe01fecff07d9e01fecff07fe
  | 1, 7 => 0xcec69e65a5300cc61e602407fffc73fffce00000000000003fbfbe00663c3fbfbe0000001fdfdf0000001fdfdf000000ffffff819dafffffff818000786ffbc00000786ffbc000003fc3ff9ff8ff3c03fc1fe0f81ffffff000319ffffff000300
  | 1, 8 => 0xf000007f8000f000007f80007fffffc000c67fffffc000003034c5e0676bf034c5e067681f9dff3ffb7e7f9dff3000000f0000fff801ff0000fff801f87f7f7ff3def87f7f7ff3defff38e666766cff38e666766fa1fffe000ffc01fffe000ffc0
  | 1, 9 => 0xcfdf9ff9ffbfcfdf9f8000007ffffffffffff807f83fc1f03034c5e0676bc0000000000001fd8d3fcf4a61fd8d3fcf4bdfceff9ffdbf300000000000060698bc0ce01e0698bc0ce0f4000001f98940000001f98901ffffe0ffffc1ffffe0ffffc0
  | 1, 10 => 0xcec69e658030cec69e6581effffffffffffe0680000ce003ffffffffffffffc001fff001e7a72f337b5fe6272c334b42fff00ffffc1ffff00ffffc1f87f800003e0007f800003e003fffffffffffffffffffff001fffffffffffe6019c0fc0480
  | 1, 11 => 0xf0c087862100000000000007ffffffc31ce7ff8003c30003f3bfe6000003f3bfe6000001e01fe0ff07c1e018c0ff0480fffc607ffe40fffc607ffe407fffffffffff867000332c003fffffffffffffc0001ff8001ffffff030341ffffff030340
  | 1, 12 => 0xf0dff7ff9fef000000000000066634f32d29866634f32d2f7ffffffffffff000c40060681ffffffffffffe01fe0030340ffff8e7fff9cfff0007ffc000000000cd2d60000003ffffffffffffffffffc3ffc7fe7f83ffffffffffffffe0e3fff8c1
  | 1, 13 => 0xfffffffffffff0f000079c007fffffffffff8780003c30003fffffffffffcfcb3a1f9890181beefcf3fdf81beefcf3fffffffff80240cffffff8024017ffffffffffff87838c3ce304ffb3a7f9e94cffb3a7f9e97a1858d0cc84a01858d0cc8480
  | 1, 14 => 0xfffff7ffffeffffff07fffe007f7f7ff3def80000000000003c3e39e18e70003e00000001fffffffffffffe1ffcffc7fe000000000000fffffffffffffff8003ffe00067000332c000003ffe000ffc003ffe000001ffffff000001ffffff0007ff
  | 1, 15 => 0xf0fee7863dc0f0fee7863df7fffffc0ced7800000000000003000798600c03000798607a000000ffb7e6000000ffb7fdcfdf9ff9ffbf00000000000007f807c03e0f8000000000003f3bfe7ff6fcfc03fc1fe0f807e19d0fcc4a07e19d0fcc480
  | 2, 0 => 0xfffffff8639cfffffff8639f667fbff3efffe007b833c1f03fffffffffffffffffff98901ffffff000319ffffff0000000f0ffe7863fc0f0ffe7863ff7fffffc001f07fffffc001f033f7e7fe18e73034c5e00000000000000000000001f00003f
  | 2, 1 => 0xf0f8e6042100f0f8e0000000000000000001f96743fffffffffffe06708ffffffe06708381a62f033b5e0180030000000f0f8e78639c0f030678619f0000003fffff8000003ffe000030c1e00663c000000000001f9dff3ccb4a7f9dff3ccb4bd
  | 2, 2 => 0xf000e00601c0f000e00601f0000000000007ff83fc3fe3fc0000000000003c003801807de7a72f337b5fe7a72f337b7fc013160185acc013160185a1067634f32d29806000c000000000001fffffc0000000000001e1f1cf0c73806070c304302
  | 2, 3 => 0x3f2ce87e62503ffceffe7e5f867634f32d29867000f32c0f403318798690c000000000000181810c08420000000000000ffffffffffffcfd00079fc007ffffff32d29fff800332c003c37fde0676bfc03fc00000001fff1ff0ff3e1fff1ff0ff3f
  | 2, 4 => 0xcec69e65a5efff8003ffe007ffe34ffff2f7034c5e0676bf004c58061685fe1ffcffc7f8000000000000fffffffffffffffc69fffc0079e9cbccded78000000000003fffff9fffff3ffffc1ffff81ffe62ffffb5fffe000fff800
  | 2, 5 => 0xfff8003ffffffffffffff8007c03c01c0003000600600c0300000060001fffff00fffe1fffff00fffffcfc79e7de73fcfc79e7de7e807030c30c21807030c30c207ffcc5ffff6bc000000000001fffffffffffe1e1f1c000000
  | 2, 6 => 0xf0f8e00018c0000000000000000000000007ffffffc31cfbc03fc1fe0f83c03fc1fe0f81f9dff3ffb7e7f9dff3ffb7fdffffffffffff0303861821817ffffffffffff989cb0cd2d0bfffffffffffc3fc03e00000181a62f033b5f800620000000
  | 2, 7 => 0xffffffffffff000c606602407f8fcf3cf3de0000000000003fffe39fffe73c03e01fe0e000198c3cc34860018c0cc0480fff00079fc00fff00079fc001ff674ff3d299f96743f31203ffffffffffff00000006000001e0030038061fe01f00f83f
  | 2, 8 => 0xf8e00039c000f8e00039f0000000000007e77fcffedff4fcbfb9f98f70fcb3a1f9890000060c000318000000000000f0dff07f9fe0f0dff07f9fe07f87c73ff1ce7800003fc0003fff1a7fff94c000000000001ffffffffffffffe72cfffb42
  | 2, 9 => 0xfff0007ffc00ffff8e7fff9f0787c73c30000787c73c30000000000000003034c5e0676fe1e1f1cf0c4201e1f1cf0c43c3f2ffffe63ff3f2ffffe63ff806000c00c018000000000003ffc03ffff07c0000000000001e1ffff0c7fe1e1ffff0c7ff
  | 2, 10 => 0xfcfc79e7de73f0f071879c6087f7f7f32d298787c70000003fffffffffffffff3a1fff9019fa62ff3fb5e1e0000f0c000000000000000f313967fffff80000000000007f807c03e0fc000001f9ef7c000001f9ef7e6040c00c00806040c00c0080
  | 2, 11 => 0xf2fee7e63dc0f2fee7e63df0787c73021ce0787c73021cfb037e5fe67ebc003e01e00e00001fff0007fe0000000000000000007ffc000000007ffc007ff83cc3fe39fff83cc3fe307ffffffffffffffc0000000001ff8dfccfcbe000000000000
  | 2, 12 => 0xfffce87ffe50fffce87ffe401f90003f30001f90003f30003ffffffffffff034c5e0676fe00060c000318000000000000fff39f99fdbffff39f99fdbf867634ff3d29867634ff3d2f43c0039e180703c0039e1807c000000000001ffe73f33fb7f
  | 2, 13 => 0xfff0007ffc00f000007f8000067634f32d2986063433212f033b1a7f9694c33b1a7f9697bffffffffffffffe000f0c000fffffffffdaffffffffffc006007f83fc1f06007f83fc1f03ffc001fff003ffc000000001fffffffffffe19d8d3ccb4bd
  | 2, 14 => 0xffffffff83e0ffffffff83e00787c33c31c60787c33c31cfbfffffffffffccc0200608001fffffffffffe0006000003000000000000000fefeffe7bdf867634332d28067634332d2f3fffffffffffffffffe0676ffffffffffffffffffe0ffffc0
  | 2, 15 => 0xf0f011819c23f0f011819c20fffffffffffff807f80000003034c580676b3034c580676fdfffffffffffffffffff0c000c0d317819dafc0d011819c2087ffc7fc3fcf8000000000003fffffe000003fffffe0676fe0019d00004a00019d0000480
  | 3, 0 => 0xf00f907f83a0f00f907f83a07ff8003ffe007868003fce003c03ffe000003c03ffe00000019dfd3fcb7a619dfd3fcb7bdfffffffffffff000007f80000007fbc001f78007fbc001ffffffe39e18e73ffc000000001ffffffffffffffe000033800
  | 3, 1 => 0xcec08665a100cec08665a1e67efc73cffce60680000ce003c3c1861e710fc3c1861e7102001fff0007fe001fe00007c0cff31f81fdbf0000000000000677b7f32def8677b7f32deffc04040061083c040400610801fe01ffcfcbe1fe01ffcfcbf
  | 3, 2 => 0xfffffffffffff0d0007f9c007ff8003ffe000780003c30003ffc001fff18fffc001fff18399f8d3cfbca781a0000338000f0fee7e63dc0000000000007fffffffffff818803001200833b1a799694c33b1a7996001ffe000ff3801ffe000ff3800
  | 3, 3 => 0xc0d3178181a0c0d3178181a00007f7c001ef8007f7c001efc3c3e39e18e703c3e01e18e01ffe01ffff83fffe000fff800fffffff8639cffffff8000007fffffffffff807030c30c207fffffffffffff3bfe7fe0f80000000000000000000033b7f
  | 3, 4 => 0xfff0007fe000fff0007fe0007ffffffffffff8003803c03000001c600018c003ffe000fffffffffffffffe62000334800ffffffffffffffffff99a5a10000000000000787c73c31cf83c0001e180003c0001e1807819d8d3ccb4a61858d0cc8480
  | 3, 5 => 0xc0d317819dafc003160181bf667fbff3efffe6780033ee00033b1a799694c038186186103ffffff0007ffffffff0007ff000fff800000000fff8000000787c73c31ce0600003020003ffc001fff003ffc000067000001f0cf00718001f00f00700
  | 3, 6 => 0xfff0007ffc00fff0007860007fffffffffffe0698800ced03c07fd9fe1fb3c07fd9fe1f85fffffffffffe1e1f1cf0c73effffffffffff00f001801c008001cb0000d60001cb0000d0bffffffffffffffffc1fff001ffe000fff8001fc000fcf000
  | 3, 7 => 0xffffff800000ffffffe65a5effffffffffff867634f32c00033b1a799694c33b1a600607bffffff000301ffffff000300000000000000000000007c1ffffffffc30007ffffffc3000033bfa7f96f4c003e01e00e007fd9d3fcf4a6000000000000
  | 3, 8 => 0xffe0007ff800ffe0007ff8001f97ff3f31fe1f97ff3f31f080c0e186086300c0e1860867c000000fffca6000000fffcbdfffffffffffffceff9ffdbfeffffffffffff8616343321203c03fc1f80f03c03fc1f80f01fffffffffffe1fc000fcf000
  | 3, 9 => 0xf0fcf9879e73f0fcf9879e60ffffffc000007ff98bc000003fffffe00700ffffffe0070021e1f1cf0c738001800c00400f0dff7ff9feff0dff07f9fe07ff80000ce007ff8000000003ffffffffffffc37fdffe0f8019d8d3ccb4a6018000003000
  | 3, 10 => 0xfff317fffdbff989cb0cd2d67ff9cfccfedfc0000000000003fc03fffffffe63fecff4fd9e63fecff4fc2f003901981a0f003901981a07807f83ffffff807f83fc1f03fffffff98943fffffff989007e59d00000007e59d0000000
  | 3, 11 => 0xfff07f87fc7ffff07f87fc7ffe7634ffed29fe7634ffed2f7fffffe067683fffffe067681fffffffffffe000000ff07c0f00ff07f83e0f00ff00181a07ff8043ffe087ff8043ffe003c07ffe061fffc07ffe061ffe1e071c30c3381e071c30c33e
  | 3, 12 => 0xfffffffffffffff3107ffda07807f83fc1f060018800c0d0033b1a799694c00000198000181a60c033b1981a000033800ffffff800000ffffff8000007ffffffffffff98ffb3fd3f0bfffffffffffc33b181996901ffffff030001ffffff030000
  | 3, 13 => 0xce0098058130000000000007ff80033ee007ff80033ee003fffffffffffc3fc00001f00001c0c30c308601c0c30c30bd0c0f8e78439c0c0f8e78439f7ff9cb3ffed67ff9cb3ffed0bcc4000669003cc4000669001ffffff030841ffffff030840
  | 3, 14 => 0xf00ff07f83e0f003107f81a00000000000007fffffc0cedfc000000000000000c5e0006fe181810c08420001800c004000f2fff8063ff0f2fff8063ff9806703f01201806703f01203c341c61e718fc341c61e7183e6272c334b59e6272cffffff
  | 3, 15 => 0x30600018c0003060000007fffffc000007f87ff00000000001c600018c0001c6000183e6272c334b59e63fff334fffffffffe65a530000000000007fffffc0ced7f807f800c0d03ffffffffffffffffffffff801e1810f0c4201e0000f0c000
  | 4, 0 => 0xf0d317ff9daff0d317ff9dbf8787c73c31ce0787c73c31cfb33fdff9f7ffc000000000001ffffffffffff81a023033841000f8600018c000f8600019f7ffffffffffff87838c000003003e41e60e83003e41e60e80000000000001fff8d3fffcbd
  | 4, 1 => 0xfffffffffffffffc607ffe4007f7f7ff3def87f0003f3c003fffffe6696b3fffffe669685e6272c000001e6272c000000000ffe0003fc000ffe0003ff0007ffc001ce0007ffc001cfbfffffffffffff38001ff6001e7e7ef3f7bdfe7e7ef3f7bc3
  | 4, 2 => 0xff3ffe7fe7fcff3ffe7fe7e17ff8083ffe107ff8083ffe100000000000000303021810879e01fe0ff07c1e01fffff07ff00000000000000c00180181ef807b83fc1f07807b83fc1f03034c40067683034c40067681f81ff0ff87e1f81ff0ff87fc
  | 4, 3 => 0xc0d001819c030000000000007807f83fc1f07807f83fffffffffffffffffc000001e00000001fff00035e001fff00037f0cec08665a100ce0006658000787c73c31ce0787c70000cfbffffffffffffcfcfde7ef78781a62f033b5f81a620033b40
  | 4, 4 => 0xfff317fffdaff003107f81a0067634f32d298006300000003ffffffffffffc03181fe0901fe1ffcffc7f9fe0000ffc000f00ff07fe3f0f00ff07fe3e07809cb0cc2d67809cb0cc2d0b030c5e0666bf030c5e0666ffffffffffffffffffffccb4bd
  | 4, 5 => 0xff0000786000ff0000786000000000000000000000332d2f7ffffffffffff004c5806168599f8d3cfbca799f8d3cfbcbd0f20080060100ff00f807c1ffffffffffffffe77f83fedf0333fdfe0676bf33fdfe0676ff81e62f033b5f81e62f033b7f
  | 4, 6 => 0xffffffffffff000c006002007fffffffffffe6780033ee003c33fc7fe6f8fc33fc7fe6ffbe1f8e3cf3cc7e1f8e3cf3cc1000000019daf0000000000007fffffffffff8000000cd2d0bffffffffffffffcc5ffff6fe0000000f38c60000000f38c1
  | 4, 7 => 0xff00f99fdbf0ff00f99fdbfffffffffffff9f967400000003fb1a7f9e94c3c0001e18001fffffffffffffe5ff0ffc7c0fffffffffffffff0007f80007fffffffffff9f90003f30000000000000000fff3bff9f97ffe1ffcf0c739e01fe0000000
  | 4, 8 => 0xffffffffffff000ff00003e07ffffffc31ce7ffffffc01c00000001f9f97c000001f9f97fe1e0e3033847e1e0e3033841ffffffffdbf3ffffffff83e07fffffffffffff9fff3ff3f0bcc4e59ff9ff3cc4e59ff9f847e5fdc0000007e5fdc000000
  | 4, 9 => 0x7f9fef0000007f9fffffffffc001287fffffc00120333cc5f9f76bf33cc5f9f76fe19d9d3ccb4a619d9d3ccb4bd00000f80001f00000f80001f867000f32c018000000000003ffc007fff00fffc007fff003ffe62ffffb5fffe62f000000
  | 4, 10 => 0xc0dfff819fffc0dfff819fff80018bc000d780018bc000dfc33b1a798690c33b1a798697bfff8d3fffca7fff8d3000000000c69e60253000c69e6025ef8698bffced7f800003fc000333fdfe0676bc33b1a60000001e1f1cf0c7381e1810f0c43c
  | 4, 11 => 0xffffffffffffffffffe65800067634f32d298606040000003fffffffffffc3c8020018001e00000ff0001e00000ff0000f00ff07f83e0f0dff7ff9ffffe77fcffedf9fe77f83fedf0000000000000033802601607a1e1f1cf0c738000000000000
  | 4, 12 => 0xcc6180180300cc6180181effffffc001ff8000000000003034c5e0676bf000000060001ffffffffffff81a62f0303400000000000000fffff807fff8007f03301200007f033012000000000000033f7e7fe7fefffffffffffffe000000000000
  | 4, 13 => 0xc0d317819daf0000000000000796743f31280796743f31203fffffffffffc000001f98901ffffffffffffffe000ccb0000fefeffe7bdf0fefef8000007ffffff32d29fffffff301203034c5e0676bc000c00000601fff8d3fffca7fff8c0fffc80
  | 4, 14 => 0xffffffffffffffffff879c60ffffffffffffffffffffc0003ffc047fff08fffc047fff08201ffff003ffe01ffff003fff000000007c1f000000007c1ff8698bc0ced7f8698bc0cedffc3cfde1e77bfc3cfde1e7787fffffffffffe19d8d3cc0480
  | 4, 15 => 0xc0d317819daf00c30780199f80000000000000000000000f0303021810840303020000001e1bfefff3fdfe1bfefff07c0ff3cf87fe670ff3cf87fe660067e34f32f29867e34f32f2f7034c5e00663f034c5e00667fffffffffffffe02020030840
  | 5, 0 => 0xc0f0e60439c0c0f0e60439f000000332d29800000332d2f733bde79f6fcf33bde79f6ffb81a62f033b5e01800300303dcfdf9f819dafcfdf9f819dbf8001800000c00001800000c0003401e00703c03401e00707fffe620fffb41ffe620fffb40
  | 5, 1 => 0xcec69e042100cec69e0421e7ffe7cffff39fffe7cffff304000000000000fcb3a1f989019fbf3ff0c7399fbf3ff0c73efffff9fffff3fffff9fffffefffffff3effffffffff3effffcc7ffe669fffcc7ffe669fffffdffffff7ffffdffffff7ff
  | 5, 2 => 0xc0d317801803c0d31780181effffffffc0007fffffffc0003fffffe1e718ffffffe1e718381bf2ff33f5f81bf2ff33f7f0fcf8ff87b9f0fcf8ff87b9ff87ff8ffcff1f87ff8ffcff07f3bfe7fe0f83f3bfe7fe0f81fffffffffffe001fff0007ff
  | 5, 3 => 0xfffff7ffffeffffff7ffffff80000000ced780000000cedffffffffffffff33fdff9f7ffffff8d3ccb4a7fff8d3ccb4bdccdf1fe1dfbfccdf1fe1dfbff807ffffc1fff807ffffc1ffffffe01fffe03fffe01fffe01fffffffffffe181810c0843c
  | 5, 4 => 0xf0ffff879ffff0ffff879ffffffff83ffe007ffff83ffe003f3ffffff7ffff3ffffff7ffe1e1f1cf0c738181810c0843c000000660000000000660000000000000000787838c3ce30703404606708f0340460670827e5fdcfcc7b87e5fdcfcc7be
  | 5, 5 => 0x3ff0000000003ff8787c03c31c00787c03c31c003c3e39e18e70000c1800067d99e000cfb80199e000cfb800ffffffffdbf3ffffffffdbfefffffffff1fe7ffffffff1ffbffc001fe0003ffc001fe0001e000e00f00c1e000e00f00c0
  | 5, 6 => 0xc00f706783e0c00f706783e007f7f7f32d2987f7f7f32d2f7fffffffff6bffffffffff6ffe01f00ff0701e01f00ff0700fff000665800fff0006658000677fff32dff8677fff32dfffffffffffffffffffffe18e7d9fffffffffff9fffffffffff
  | 5, 7 => 0xffffffffffff0fefeffe7bdf8790040030080790040030003fffffffffffc3fc03e01f07fe1e0000f3801e1e0000f3800ff2ff87fe3f0ff2ff87fe3e07ffffffffffffffe34ffff2f4003fc0000f80003fc0000f80000000000000000000000000
  | 5, 8 => 0xcec69e658000cec69e658007fffffc000007ff8000000003ffffffe00e03ffffffe00e01ffe62ffff801ffe62ffff800ffffffe60240ffffffe60240067004c02c09867004c02c0f7030c4606668f030c460666fa0018d30004a60018d30004bd
  | 5, 9 => 0xc00600200000c006002007fffffffffff806000c00c0f7fff1a7fff003fff1a7fff000000000f0c738000000f0c73e0f0c887862100f0c887862007ffffffffff07ffffffffff03c03fc1fe0f83c00001fe00006019c0fc04806019c0fc0480
  | 5, 10 => 0xffffffe04210ffffffe0421e60000000c00060000000c0003fffffff9ef7ffffffff9ef7ffffefffffffffffeffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 97 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 97 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 724 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 724 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 724 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 724 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | 7 => 268
  | 8 => 183
  | 9 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe5b77519cc01aa01b2a1e8dd92d44b00
  | 7, 0 => 0x24e0530f24a340dd24a1ae6b248a766323283cb82311530a224177ba21a5aecf2194411820d44a151ecc99401e107f421de7cc691d4ba48b1cf51ab41caf01861c885ade1bde84e51ba8fed21b4519ec1a8af6b41a04d414199cc2f11907633c17e67a6017ab9634178461181720c066171fe5ec15579fc71451c209137d159a134c44e712f0a6e212a98643127e368512462f1e120d0f3e118dea881155d4ae103c93000eccfaba0b1c73410afc95d40a6e173a09d8729d09a77f170891d3ec088f503b084799070821f78a0754c31706f32c2d0653c13a0630f1ee05b2248e0587632c05521b8604c274a2047df74f02d6b59702ca036001a834d500e34541
  | 7, 1 => 0x54b7c9be5476faa352339a1450c39b6d506e1bf95004d0004efcab694d21f0954d0f6d064ce7ac624cdd8def4ace0da24a80de3d49e376e448f6e8af48eba98648a6f85547544eb14754165347495d3245553f8843780cde421dfd1940f555e2402ec0493ffabab13ea76fab3e02b9c43dbcee893dab0aa53c9cfe8a3c8f08663c2ee0bc39781cf5389f56f03868cd53383f350d37b8b733379768c23526312034db72123382461d33215d393287521c3133914830f8a76830c1874830be6335305d900f2dc727c82c6e6e9a2c5a52702b7ceedd2b3cd3fb2a4594b82a2fc90329e34875289256b12763fe5f274327e326a5ba0d26041914257918a225018efc
  | 7, 2 => 0x9a9628919a6727909a1ae87b99a96ef69805368395f34f358d9ed34a87ef607b85561182840328a083c2f05080fba28a800a23d07f962de77f6b56597e0913087c64cf447c19601d7bf0e1537afae88b7aa0a1a179de4ed477b1e1af771bb92a75f9ddf475b65fd3748a805b733a1d1070f82e5c6e1219f96df680d76dc9ac696d80e6b96cf2899a6bc0c0fd6af397156adb2ea16963bd9569374aad68ee89f36881a0636834ef7c67292f506702857e650f5a9264db244e64b7501c6494b5b063e0daa363d7187c621c3cdc61c56d4a613ae8b160dd60ff5f57bf115f2df20a5bc1c96e5b5bdba75aa1e56e5a7504915783654a577cac4655d730b655c962ed
  | 7, 3 => 0xe2352859e08d3bc3dedfcd84dbdf69a9d9c165f0d70629ebd64f1a55d5669d3bd4a27a0dd42be58ed27c8f94d130158dcf7a7f36cf1dfca2cd3d5fe9c94815a8c8975266c7a0dc61c7483a8cc70458cbc6a3567dc653f241c647bb61c61e73d1c5848473c5321e52c325296ac2fecc44c2931cfdbfa908e1be31eb63bbe8538dbbc864ccbb8f9513b94a176eb84a5fdfb73d7b21b5a4d64fb5422f97b4cd11d0b45a1eb8b2d13a93b2998481b0f637fbb0b58761af8f6a00aee6cad0ad2a5e06ace009d8ab3b19a6aaaa1b96a8d2b317a8be96eda81cbdcfa80be5f2a76f3fb1a4050625a32ca2e7a18251f9a11191f4a025d6c49e814a4f9ba417d19a9a9c9d
  | 7, 4 => 0xf982b92ff7335d8ef72cb833f44186f1f16567ecea557739e77c9626e7589123e6377d56e5b77519e38016cee2b1e16e
  | 8, 0 => 0x36e56d9c360b263134f24128340a2dc33380ffa73375fbca326090e231caa44b3011811f2e8161812dc2dfc42b6edaf12b61d0852b3cd3fb29dfd5362763fe5f26f7bebc260db4f02603f20d2301d1c9224177ba219736711f6c42e51f1de2f31d6cc1251cca14431bfa5e071b87837d1b097c1b1aea0a4d1a8a871e19d9378517f80b7217beeb92179e925317876dcb15dc6f6415c9f8f4155c76d315579fc7153db50e143b447a13e03d401383d22813753dcd1203cd3d118dea88113370610ebf39420dd52f760bfe0a830a79ceff09b19a3509362f25090539cd087bdfb407c4f17b0630f1ee0542e9eb0335e21d02ca036002364b0c0207384501203cb5
  | 8, 1 => 0x8556118281825f167f4e6f717d23de617c5139427c19601d7bf5a68f7b9511f57b82b3777a915ed178684b4e781bbe8877b1e1af7656ba3b758352767546e97a74b531aa7432ac4a6ffb47d66fdeeb236db13d6a6d7021b16adb2ea16a5537a66990f250698745fb6905f1de687be4eb670c27f96633c4bb63e0daa3632cf89862c0d36d62656239621093cc619d587e5eb5aa6d5e9808fb5d220a4f5c746d025a659f515783654a5709eed6550926415259d3f650a5f51e506e1bf94d654bd94d24897f4ace0da248729a87475dbbe84732c7a14693eb1843007ac4402ec0493f2081f13ea9d6383e8e344a3e70b6583e5133443bef7fd43ab9038338b59803
  | 8, 2 => 0xff30cd78fa6618c0f7e6f7f4f586e753ec49cb77e6b6c017e052c65fe04e20c1df995cf2de2301cdd85ec19bd6f86189d64f1a55d64c5e49d4950c5cd3c19d67d292fa8ecdfdc547cd75390ecd3d5fe9cacc134fc93813c2c83e8c00c74fc98cc2bc3d74c28895cfc25b793ec1da9248bf932072bf203be4bd29a123bc493651b94a71c2b6c6f64cb270e6dface824dbaba72f48aaaa1b96aa8f5ebaaa83b7faa854886da7451c109e2ebeaa9d74f30899563c299953801d973ed5bb9710f950954bd84392251e76904481bd8fd5b8278d7050208955c91a85618e77
  | 9, 0 => 0x904481bd3f2081f131caa44b19d9378513753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x508000000000200000000484000000000000008000400020000108000004000121000000000000000000100008000400000000000000005c200000050800000000006100
  | 7, 1 => 0x800040000a1000000800040000000000003840000000001000058400c200210000002840000020000000000004000321000000d84000002000100000000000022100
  | 7, 2 => 0x10800000000000001000058400000000000000c840000020001000000005c200000100002840000020000000080002420000017080000000001610070801840000020000
  | 7, 3 => 0x908000006c20000010000000014200000190800000400000000000080006c2002100000028401c200e1000000c8400420000000000084000002000150800000400000000
  | 7, 4 => 0x58402c20021000000000040000e100b08000000000000003080000000002210000000000400020000000000006420000003080384000002000000001840000020000
  | 7, 5 => 0x80002c20000000000484004200a10000000000000036100000080000000361000000000000000e100000080000000061001080000040000000100000000400020001
  | 7, 6 => 0x8000042000000000038400000200010000800000001210000000000400012100000028400000000010000000004200a1007080584014200210030800000000000001
  | 7, 7 => 0xb080000040002000100000000400000000b0805840042000000000038400000000000000000000000e10000008000000020001000000004c200000000008000000020001
  | 7, 8 => 0xc20161000000800000000000100000000000000001
  | 8, 0 => 0x4840000000000000080000000000000000000040000000100002840000000001000000002c2000000000080004000200000000000000002000000000000400020001
  | 8, 1 => 0x20000000000001c2000000000098400000000000000000000000000000000000000000000000000004000200010000084004200000000000000400000000
  | 8, 2 => 0x8000000000001000000002c200000000000000042000000000088400000000010000000000002000100000000400000000000000000000121000000000000000a100
  | 8, 3 => 0x184000002000110800000000020001000080000000200000000000000000000000008000000020001000038400000000013080284000002000070805840000006100
  | 8, 4 => 0x80000000200000000000000000e10000001840000020001000058400000000000000000000002000100000000000000000000000001c20000000000800040000e100
  | 8, 5 => 0x400020001000000006c201610000008000000020000000000000000000000000800000002210000000000000000000
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 224 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1239 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1232 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1239 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 (range_split z7_736 z7_752)))) (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 z7_864) (range_split z7_880 (range_split z7_896 z7_912))))) (range_split (range_split (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072)))) (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 (range_split z7_1216 z7_1232)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 658 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 656 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 658 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 z8_432) (range_split z8_448 (range_split z8_464 z8_480)))) (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (4483375884675638215684556328359917567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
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
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_95916__k11_aux

theorem PEqualNP.Outside.V_meta_95916__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4483375884675638215684556328359917567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4483375884675638215684556328359917567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95916__k11_aux.upper, PEqualNP.Outside.V_meta_95916__k11_aux.lower⟩
