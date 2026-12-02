import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126451__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aaf5aa
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xcacacacaaaaaaaaacacacacaaaaaaaaacacacacaaaaaaaaacacacacaaaaaaaaa
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x50a050af5aaf5aa050a050af5aaf5aa050a050af5aaf5aa050a050af5aaf5aa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xcfc0cfc0ff00ff00cfc0cfc0ff00ff00cfc0cfc0ff00ff00cfc0cfc0ff00ff00
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xc5cac5caf5aaf5aac5cac5caf5aaf5aac5cac5caf5aaf5aac5cac5caf5aaf5aa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xc5cfc5caf5fff5aac5cfc5caf5fff5aac5cfc5caf5fff5aac5cfc5caf5fff5aa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (9, 1), (4, 5), (4, 12), (9, 8), (9, 13)]
def r1sG : List Nat := [0, 0, 9, 4, 4, 9, 9]
def r2sG : List Nat := [1, 8, 1, 5, 12, 8, 13]
def mpG : Nat := 0x7f
def pool6G : List Nat := [9934410416385]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f69373d643fc525303647942a
  | 4, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c11110c0f300c002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x541ab0d066883
  | 4, 0, 0 => 0xa83
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc1bcf90064
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2c324fca84d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_13 == dom_13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 5 := S_13.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 1), (2, 3), (4, 5), (37, 5), (6, 7), (6, 38), (32, 33), (37, 33), (34, 35), (34, 38), (36, 38), (37, 39)]
def r1sG : List Nat := [0, 2, 4, 37, 6, 6, 32, 37, 34, 34, 36, 37]
def r2sG : List Nat := [1, 3, 5, 5, 7, 38, 33, 33, 35, 38, 38, 39]
def mpG : Nat := 0xfff
def pool6G : List Nat := [40841464840449]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdf005136
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000f0000000f0f000000000cc000000ccaa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc8cbcc88332888
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e3ce20f329df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (9, 1), (4, 5), (4, 12), (37, 5), (9, 8), (9, 13), (44, 12), (45, 13), (32, 33), (32, 40), (37, 33), (41, 33), (41, 40), (44, 40)]
def r1sG : List Nat := [0, 0, 9, 4, 4, 37, 9, 9, 44, 45, 32, 32, 37, 41, 41, 44]
def r2sG : List Nat := [1, 8, 1, 5, 12, 5, 8, 13, 12, 13, 33, 40, 33, 33, 40, 40]
def mpG : Nat := 0xffff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbbebc898b619c79da4f2626596742cca8bd349dd81848cb761539fb05d45a58f
  | 5, 0 => 0xb229b2e980b37b3d8009a0d86d6501a26be951bd5044673d111e74520d5ee7a6
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00000c0f30000003300c8880000c88b03000003030cccc00000002222000022220c0c00000c0c03300000033
  | 0, 1 => 0x333000003330c8c80000c8ca02000002020c0800000c08111100001111cc880000cc8a20000002200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x36dc436b247642434a0439484762143654432104
  | 5, 0, 0 => 0x3642850342043642050362143964253e64253642c5364215
  | 6, 0, 0 => 0x36424
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe7e3c4f3e49338ff2072e46cc71c3b
  | 0, 1 => 0xf3fcf3fc122093208d1bf3e462c4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc47cbd237bd03b8fc0036adfc47342d
  | 0, 1 => 0xcbfa37bd02a803b8c952ffff0280
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbaae5a5b55469d290d2d7506fd065af5c81ec141b2bb5700b9cc88107dd3bd5
  | 5, 0 => 0xb77acba790d2d7508c23bb307fefc1c26f5bcf95376cf2bb2b4b11831ab71f56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x28402008006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xfe24
  | 5, 0 => 0xffff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

def isoMv_46 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (9, 1), (2, 3), (2, 10), (11, 3), (4, 5), (4, 12), (37, 5), (6, 7), (6, 14), (6, 38), (9, 8), (9, 13), (11, 10), (11, 15), (44, 12), (45, 13), (32, 33), (32, 40), (37, 33), (41, 33), (34, 35), (34, 38), (34, 42), (43, 35), (36, 38), (37, 39), (41, 40), (44, 40), (43, 42), (43, 47), (44, 46), (45, 47)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 11, 4, 4, 37, 6, 6, 6, 9, 9, 11, 11, 44, 45, 32, 32, 37, 41, 34, 34, 34, 43, 36, 37, 41, 44, 43, 43, 44, 45]
def r2sG : List Nat := [1, 8, 1, 3, 10, 3, 5, 12, 5, 7, 14, 38, 8, 13, 10, 15, 12, 13, 33, 40, 33, 33, 35, 38, 42, 35, 38, 39, 40, 40, 42, 47, 46, 47]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 96
  | 5 => 1243
  | 6 => 1562
  | 7 => 330
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6a467837696566305c37c2825733566c56c3957954115ce85409bc2851554ed04fabcebc4f91ccf74d5655e44d349e4a4d3417e14b824a6f4a235605494bc57744f116263e4638303e24ce523c4df1f53a92cd9338e079b838b687a9387ed55e3861a95f36a11d5c34c02395339ddc1c332b216232f362b631f859782fa5017d2e2f95732d6d4bf72cb7e9062bda51da2ba467792a9fb670289749dd274549d2266c0b3125062dc2249f2e9a2320b92021f4066c2041b2911abc8e161a6144ca191525b51796b852167df9ae15bac05b1428c8f51305a05210a229a30cd120e10890575f084d36f80847f49b0783a53b05e24e6c0424ffdb03e1af2c02155e92
  | 4, 1 => 0xf622c587f34442b6f0572a3fe98d1f3bdd83fe60dc64773bd6b6d123d1b0ab8cd1145e43b1499631af43e631aef29a8ca72595fda6e2d549a47e4ec09ef06c859c2f099a96fe1e9a95ff75bb8dbbcd838c3689f38c0979a889b714ab8992feda880409af7ecd67697bfe427178aeb0bc74f517f174e8d76a713e48116d7d312d
  | 5, 0 => 0x779d1eb075a3e77075627e906d963fa06c8027606aeb6db06aa00d1069f77b106912bf4066ac6c8066132bb06591013060945f305f7c81905e000b305d5a0eb056c3ea40557e1d10535df16052f3b77052b13190529ddef04d8805404d1100304a7834a048d7e230489093204798874044c81c003d240f303cea82f03914217038582d50384ae5a03540aa80322a40f032098e402f7278402a99628027d7f9d0256f51002313d0c01db888301c9c45301beb3d4019d6578018e8e1c017b31b301734e4b01631581015562c4013518ba01309c4d012f60a301223019010a146b0100e2cd00e591e500b6c10200afc3aa008bdde10070f0650022205a000f1373
  | 5, 1 => 0xe0e0a210e0d41930e07d6570e0164280dc4f5a70d8d0bfe0d74ccc70d6850d90d314b4c0cff21870ce1c7010ccb5c5e0cb7c8ca0c99820d0c7b96e80c74f5ce0c678d7c0c4ca6260c354ca70c16f0e10c0d658a0bd7feee0bc0165a0bb770130bacef850b995d940b688ecb0b638f590b382f610b1d2be60b145b990af9d8da0ad9fbfa0ac724260a78a5e60a0a554109db111009bd947109a62c950995b57e09784941095de148093ebf3d09310e030919db760905854f08e9229408d6b98108c4963e08b5cb4208a8d5f6083ac8350830136f082779fe080723c707e23adc07d29db507d03d5507b2be7407ad793a07a9652507a7493a079c514a07982f42
  | 5, 2 => 0x151356cd14c0035914976820147c12551433b4761414015e13f7efef13e6eaa913d5975b13d0a78113c4e7eb13a6b6dd13932be5138b4c4c1388608913548a1d135196b913068ce012cc991c129c54be1298722d128f8bb21262c937125dc6b312598feb1232a88e12234380120e226511b758c1118d99e7115d4f50115c252610ebef6d10cf3a1e109e968b106a8662105fb449105da1f1104aa378103ab46e10384dfe10343468101fbfe4101e1e710feb44b40fa4e1410f9f5df50f9ced900f8615460f6bc4980f66eb510f5cfb600f551a730f5085300ee9d37c0ee96be30edd00690ea2b9d70e8ec0220e5f5de60e5dfa600e4a09260e44e3c10e1ab016
  | 5, 3 => 0x1e0213c31ddb7c531daaf3eb1d92308d1d4918631d2346f41d14ff5e1cf54c2c1c71cf551c483d071bc878a11baea48d1b6e4b8e1b29c5a61b137ff81ad5f1001ad254291ac90df41a720e0c1a3d97ed1a2ffef31a0ea87f19d306b0199d379219844e5519428bd1192fdded192854a01926ddf51920d99218fcf02218eaa22518c0f94718b6b35118ab16aa1876119b1873819018290f88180e92ef180cd4c2180a313d17d2000b1793e65b1783e0bc174c1aa0174b5abb172f4eda171b59e1171b592b170e1ebf16ff263416daf36216cd27ed16b552f5168afc82163beb79163312ce15f5db5f15ef241115ea37e515d476bd157d082d154336061542e0cf
  | 5, 4 => 0x27bff748277bc7902760f578271ee46c26d7c72226d050732640913e25ac9cfd2599aa0325821fb3258160df2577a32c2513bcf52511afce2502eb8624f0f5ea24ce4da424b889372476c61524710d0a243f77de241f619b24049ec223e3bc85239e2736239a9c0123928159237928c223624371234d650c233da58722bf848622648915223e2b5e2206e0dd21a404a82197e445219510f5212ddd932117e06020c74b6820c5e46420bb8aef20a9a70e20a810512088426c2086e8812069408f201f192320186943201798ff1fe2cccc1fadaefb1f9c9feb1f9a38f11f9845b81f1d679f1ee3fe851e8953fa1e665c021e5f91421e3c588b1e15f4701e0a5f82
  | 5, 5 => 0x3082a53a30695e9d30499d7b2fd7473f2fb6e97c2f9a18892f60fd432f550c8a2f32efc82f2ab0c82f0a6f862f0564f52ee930052ed820f52ebb10c02eb5d9502ea990fd2e9788342e6e6c192e6aaebb2e5c9fe42e52ff7a2e27a0f02d8b1d092d8a499f2d737ae32d3393e42d0d630f2cfe9cea2cda787e2ccfae682ca670a82c745e822c63af122c4ab7622c3fa6a22c3a04d02c1477fc2bb017d32b94b2822b72f4992b5bdc002b4bec072b3d31a12b18045b2b0367d12af857122ac20aa72a87533d29e4a9a029c95d3629ac3f37297918f72958871c294a2989294642842928f570291842ad28fe7b7028d69448283b23ce28335a2827e2a36527c88ee3
  | 5, 6 => 0x39c2d44739b41dbe3964ab8b39285dc839223755391e7a6a38e51bb838c9ece23898bd6938121552380ec53737e75f9337b58dac3785b2603782c5ac377dc63a377acc0e376af2443764ef8c376127dd36fc161736b61860369f3abe36844a39367a437a36568ecd36487e3136281caf36267248362140e2361c20e4360bd17d35eff9ca35d18ecc35c20e1b353a0ca035191931348ec4353474488734441447343e9ed73409ceae33dcc1e533db2d0033b2471f3399ec4933963f83336a6ec933271255332651c732a04834328c5a603250c6f53212d2643205c75231ebf31831abe26231946b89317ac8dd316d9296316b1467310b11c530d5f543309806d5
  | 5, 7 => 0x4262935f4245e30d4240637f423a86ab41dedcad41c7d7d541be54fd418aea464141485c4134076c411eb52441130d1a4102e0854101cdbe40c25f7340b5c00c40b5977740a184404098cd1b4090342540896a8e4064196a40509cd33fcf60443fa7ad5d3f851e853f57e64b3f057fc93f02a0303ed13c863ebfa64b3e908d943e70600a3e6bfb553e4638303df88edd3dc6301a3d9a27c93d1746b83cc5caa93c71a8673c41937d3bf484cc3bdc6cae3bb9d5a93ba04c273b8cd3333b7205ca3b3918253b23d65b3b1dcdd23b107d913afd692a3af8b1a63ad0338c3abb60cd3a7aa9613a6de9a73a4e98aa3a33d81c3a2fbc353a1d984739f0483939c52a14
  | 5, 8 => 0x4ceebcb54cdd67714cd5a8d34cb0a4404c925ccb4c8293554c7d62f74c72750c4c5fefe14c4b0abd4c271faa4c067c424bd8a48b4ba78dfa4b824a6f4b4016414b0d7cc04ad667564a9709654a3e1fe54a24966349f9353549f70a9b49f6e1d749efdabc49d720b549c524ee497afdbf4976049c4975f80a49670979492cf8b7491c14314838dfb048209cc247f95d4f47d6d73847925d1647657c9546fc274446d97715465417d646123c3b45c6ffb945a4c0084585a2c04580a2564570bc674510386b45077a62450053ad44e8b2a644b9bd48440c1f9143d2746343be0a1843995eee435f5522434f198e430658a642e3a757429c0361429ae1844262beaf
  | 5, 9 => 0x57f8018d57b4542657aa2fd657a28864578f9802577003ad574ad0255749bf8357296b8357112d83570e5142570a69a656ba420756b33e39567d0a985637a84e562d1602562aee455617b8105592f14a55902b13558cda4155571beb54fc658354934bf35463425e543b9c0d5426db2554123afc5362c68952e42b12522572b151dc704851a807e3519e3fb9519002b55187ab3251851ea1515bdebc512699d4512587d550b822cf50644f7a505a35c050247987500d447f500ada185003e3844fbc6f6a4fb17bb14faba4494fa0dd334f5d2c514ed76b514eb4fa6e4e9367554e7e3d654e7055f34e1953714dfdad654db68b204d349e4a4d168a5e4d0b7a7e
  | 5, 10 => 0x63ee6de863c58ca6637fa333630fac9162ef96d262dd648f62c64a3e627f57c8627e1a636210b74a61ad80c261a60796615555cd6142a2096130d647611226aa60deb9f460b67e7860b40838603310ae6021cfb45ff3a3d95f9fd0845f95b6ca5f783e3c5f465b225f44b6995f4218755f213f2d5f1810a65eef104b5ec5ad575e43872f5db3c2685db272c15daf8fe15d2b40d15d123ce05d0ee0315cadb69f5ca5eef55c46f9b05c1222845c0e8dfa5ba774765b6f436b5b2f5d3a5b136c845af93d455ad94dd25ad0c51b5ac7d2675ab3d5b85a7add865a5d1c2459cb1f0c594fa6ec593245e358b5178358b1791458ae908058a7194c583bcb23580753ef
  | 5, 11 => 0x6def49226d5b57296d4dfbff6d45504e6d067d096d0649fe6cfeecdb6cf795976ce9a7486ce020e06cd585f36ca4a0176c9dc47d6c469b3e6c34d1be6c1ed9c16c159b846bdb6d4e6b9f052d6ab8ede66aaac4756a7f0feb6a1cf6fc6a11d4646a10662769f42ee869abb25e69a226c269656630695ddfb3692da67e68b09d3368abd422688ce8df686329926853e474684a6b7067f69af067a50a6667844cdf6753a41267351caa6731298d66e1e1b566d7b9f566bc2bd566bb123866ba405c6682efdc66436e3e66230f1a65bed4b665b88ba265b6e81f658ce55965666f4f6538b14b652f3f1464b066606477110164751b4a642c462063f7dd5463f71f87
  | 5, 12 => 0x7b5a5acb7b3fd3707aec3c277aa4c7807994ae2b7952cf5f78e7336878c5178c78944f7078726032783cbce5783c83e077eed30677b6d7cd77acfb48777d9705775ec92277321bfa771f795b771c6f4d76c614ed7680396d767e2030767966f37625e8db75f5b25675874d837545c9b975459d42752696fb75144064750797d474b9b0cf74a6263a748dbd18748031cf743b110473fe9fb673d5fc167341886772db55b67287d839727d8d26725e723c725cf89e7238d09b7182d48f7181c346717f26fd7167d63b713d3bf271251205710dd0ec70e557e6707e23137079878a7069fca37063a8ee6fe9974c6fc832aa6fa930cd6f804d7f6e8888aa6e0c4b30
  | 5, 13 => 0x86db470f86c58b9786aa45ff869a4a2c869514678645785085f2c74985a5112585886e6f856a5ef184ce215384cbaff584b462ab8475ca7c84678caf8431e262842cbf328400ef568302545682dc2b4d82d035e382a8bfa082a519c3826a03618267f684824b0184823200cd81b90e30814a2627812d32a2812c1e9d80bddd4c805e46808020d8f07f9d5e727f8416eb7eef7fd57eef1c8f7ea001b67e7b4b727e3f9b747e277cea7e2157027e1d64687deb0a977de0cf5a7dc1b1d77daa39967d9b50407d00b2da7ce1ab437ccb0d477c4141777c3810ca7c301f0b7c277b607c1ba1ea7bf9a18a7bf2824f7be907f77bdb921a7b9664257b7ef8877b6373d7
  | 5, 14 => 0x961c5d30961564889547dd5f953d166c950c7bc194c61e629488e32a942ad278940ab84593f06bcf93762c7e936d636c93435197928a9d5a9210ebf591b944409198aa7191740507915bfcb9914975f59136cd7f91273123911c069d90bf5e4e900623878f4842638f09cdb38eb98edf8e8115b88d7ea3fe8d5cd80c8cd96a688cc1c09a8c8dab7b8c4fa72f8c391ff78c1586e38bf4a0168bf3afb68b838eb38b7503658b1c544d8af559758ad1e52f8ac8043c8a62f5e38a58a8848a51969989b8f8cf89a3436a899505ab89367a7a89253371891264ce89005a1a88eb0e0b88b0a208884689be88312bcc876f91f7875973108732520a86ed12d186e87c52
  | 5, 15 => 0xa565a4e8a550e592a5051919a4de2703a4b010aca4a451dba4685dafa436ccefa3fa52a6a39ea7c4a374c2f8a366cb63a34d7977a336aa00a2ecdc51a29796cfa27de15aa27d1caaa25ec8c3a1fb6305a19955e3a1638d42a12f6903a1257720a0f52c77a0e550e5a0d42b7ba0cff2f3a0724e899f3004f49f21e36f9f0ef6c79e888cae9e7dc5d89e77bb719d6fd5349d2807cd9cf4ce8d9cdf2a1f9cc80ed49cb3c1399c53273c9c4c76209c18eb3d9bd459339bd0682b9b61dfa09ac09b459aa84f999a7f19fe999bb83199241cd79918fb10990948ec98e4d8e79808333d97e178ab97a278b8978de3b6971d594e9701133e96ab522396a57ce8968cdceb
  | 5, 16 => 0xb6c955b5b6b7d868b69de455b66dc713b66cad59b55e9b0eb4ff8451b4a125f2b41cdbefb4141a6ab40d631cb371c3aab2b95042b28530a0b256711db23a4cacb2162efab1f67996b1a81013b16c871fb145cdeeb0cb84ffb078d443aed08499aec2f681aebcd596aeb12c28ae9366fcae7afdd8ae5d6479ae024dc2add516acad861c14ad2e59bfacf36051ac5eed54ac5bc2c0ac158a06abd3e4c3abbf40b8aab0617eaaa49882aa9cad72aa99039daa85cc87aa78921baa2fb46daa12cc2ea9bacdc4a996255ba94b8fb6a8b6974da85f9de1a84f624da835d8cba7e7098aa7bc4be3a7b7800ba762634ba750ed71a67a8be9a602e589a5ad9864a56f66cb
  | 5, 17 => 0xce8e49b7ce89df41ce879da8ce67dc86cdb6ca0bcd9e4b78cd97c82ecd880ba3cc4a4e3bcb2f07fecadfd7bdcad913d3cad565a0c9cfe914c9c0cd75c95a6d26c8eeb6a7c879d4acc85275e7c8420797c64a273fc62e5650c6242c01c604a657c5e482dac5655d70c509cee2c4ee8f7ec449e0cac362e9b1c2f1329ac2d230bdc2cde96cc2c07ae9c2aef285c294d8cdc251c5e0c1ea56ddc1c35c05c067160abfd96362bf988842bf4c1c9ebedd67f5be52eb86be3d9487be108a12bdf9a2aabd0ecd31bcb49ce5bc65f7cabb917c5ebb6cf7f5bb365df6bb22ba34ba933a09ba3d5490b9b3359db8c7e533b8bcac4eb89216f8b8904d17b84bb385b6fcf4b5
  | 5, 18 => 0xec205da4ebdac14deab6e3a6eab2f10cea573e7be84f650fe82bf0c9e7ffe450e7e4a0ace7d56014e78775c1e52414c8e4aa83f8e30ef397e30e2f43e30b4a94e2a139b9e2304017e21cda27e165d7e0e126f59ee0e0cebee020a313dfff255ddf9f2a3fdf779922df686871df58aa1bdec2f328de7fe4dfddba9ea9dd9e8a90dce5711bdcbef124dc01b0d8db339ff4dac59a71da84d5c6d9dfe92bd9be8b32d9317315d8f06ce7d83bd752d81d1479d81bd0ecd7dd629bd637b366d61ba287d5d3ccb7d5ad9458d530434dd48c2794d43dd7c4d42a1088d34fcd00d2f24b3ad2ef91e1d2a6c8bbd26fa2dfd11bd825d11b7359cfdcfefcce9cdcbece97c664
  | 5, 19 => 0xffb0715aff584643ff3065b5ff0fb14cfed67952fe2e3715fc9bb02bfc8a108efbc59aedfa9b9ce9fa461263fa405a4cf9c5bcc5f99bebfcf7a8896af6a47fa9f47c9a06f40e50d5f3829f75f164c3dff10f6e71ef47bdf0eea9a09ceea3818fee3245c3edd570abed2a921d
  | 6, 0 => 0x5c3e2b405a678da05a48910058fe46505701154056137be055f0b980552c144053fdb7b05353e5e0514dc9305138ccf04e81dcf04d6d11304d5120004a9ba6904890932047f0108046b55f70462f14a045edd9f044e719a04407216043f57a20437e06e03de83de038afbb303890e0f0330457902fe436a02f700fd02e92d5f02d4e18702cd805c029e8056025be0c9025a0a1d024179dd022e5955022c3467020b6cf90209f48f01beb3d4018b3ef60180eee401675cc8014fc6f0013e8c4f0104e62600b85f2a009f3001009d5985008d2738008bdde100844ac6007e1eec0072984b007238fe006e62e800604dbf003f8b4f0038407200326c1b002e38d0
  | 6, 1 => 0xcfd36fe0cf7c5c80cf59a650cdbc9ec0cbaacda0cb8ef060c678d7c0c3b59820c21f7b80c1b28770c16e1300c12312c0c11fbfd0c0f44970c07e11a0bf0396e0bb770130b96341f0b382fbc0b2b2d270b14196e0b05fbea0aec0c210ac20cfe0a5ae0680a21bb660a11b0e40a0561d809ebc91e09c790d6098a5b310982be98097c4da90975abfc095c16ae09460a1c093df5b5092d169308fca0ad08eed56308d2d43708bc714b088e27220888f35c08673eba07f750fe07e0ac2707d29db507cb011c07b89eda07a4266d076cd7c807383b98070eb83506e64d7c06d8292106cbd7ac06c8d93e06c8027606a2129606a1f4e506a01d970692cc3b06197a7e
  | 6, 2 => 0x13e581fa13dcc97313db329213bdfd7813bb62d013a6b6dd135d8c0713373af0130e81c81304ecec12e1a01512c09ba2129b26b5128aee901289e95a12773639126bcac912598feb123fce6e123608d91210df1811c93aec11b37b98118d99e71176efe1115be9351153ddcf1140a461112904cc110ad0fb10f24ca410b6cbb91047ecf110270c3610211242101de97a1015036d0ff8c0db0feba7040feab03a0fe829f40fe6b86b0fbd0d420fb99ff60fa4accf0f9bcec90f90a0730f8615460f73c17c0ef6904d0ee011f10ed35d450ecf7e430eb7f6fb0e8f169d0e88dd680e76891a0e7023560e6a94520e3d4a0a0e3b34940e28fd9a0dee37fb0de2e4dc
  | 6, 3 => 0x1a2ad3771a1222ad1a0f20a51a0ea87f1a05ec0819cec62c19c46cb719c16c2719b1053419a56393197f6a84197e6ec91979b26d196f1ee6196b3a75192a54c918ff14e618c750c718b3cf6c18ab16aa186ffbbc184a1d881845b2d3181f43a5180551401801c438178ca3f4177d6dd9176af61b1747ef93173d961e173c536c173a7eb3172f4eda1727b2411720d1bf171b592b1700d79216f9767916ed0fde16c52f6016afde9316a858d216a801041696946a16934367163312ce15f5db5f15def8d615dd75ef1569adc7156609b4155ab9b1152633ac151bda371518d9a71509f55514fd410c14dd937514d49efd14581887143e5f251411d72413f7efef
  | 6, 4 => 0x20aee54520a9a70e20976a3f207f734e207d4491205e97e6205c16222009fec71fcf4c921fc4ee9d1fbdc1041f57c60f1f37df861f1d679f1f17085a1f1642061f15cb061f1140df1eeef0571ee9c97b1ee177821eb841a51eb522651eb3ccb41e6c74301e4540011e3245fa1e1b95bf1e1a2fba1e0a5f821dc24d771d92e6271d8fa3e31d6e73c81d43eef41d3db5091d2ef1d61d2d7cf61d2777031cfda4c61cd3b5f21ca526cc1c42c22c1c3a42fc1c1e1e601c0fb4e41c06dd681bf470101bf181331bd0189d1b8af34b1b1c3c631b0d84621ae6a9b31ae041041ad010b41ac00a291ab23b511a9f58811a9bf5a31a720e0c1a66ae311a58787e1a4d739c
  | 6, 5 => 0x259fd128259c133125947698258de4ff257dbca82542f1e225315c69251e7d0d251cb638251c6d4d25013f4b24b1c5ad24b0f85324a6d43024a6a8412481ed02246b0ba3246658272445765f243386d5240a6824240560ff23f6111c23e4002023cd840723b2e09523941d5b2385a21d237b1c76236c32302360d425234f238522f97e8222d7a0e9228c4376228bf96922761c7f2264362922523b65224a02d222407881221b0c022202185b2200162421f6eb2a21f5701421ef4e9121c56a6421ba231321b8d82e21b6411021b05b8f21a6e8b8217e0494217ba978217576042168edd521590d43213433532132a93221074a2320ec007520c8034720b4bcad
  | 6, 6 => 0x2d8b6c982d8211bb2d564e972d55b0c42d4c41cd2d08502e2ce6d2aa2cdeb0ac2cced7b12cc6641f2ca93bc32c62f80d2c304d382c29638b2bfc683a2bf6e8582befe00b2be855512be1a9422bd85e3c2bd1d9282bbc17cf2bbb15d22ba0e59d2b03c8442b016ff42af857122ad312412a7a4e582a1704bd2a0b91be29fb8b3329d5dae929c7cbf329a70ef329a459d5299d343c2996881a297347f9294aa1af294a29892947dff9291d929429018ea228bba05c2886f11b28725cfc285bd4692857403328543e852846b1d628436f92283a95f02809ad9e2809866527db42b227a68432274709eb27175e8c26ed09f4267d03492634fc9c262cbb18261c23b8
  | 6, 7 => 0x36eefafc36ea1f8436c63be93658cb5e3654b14c362be7c5361ddf9f3602a4dc35cdb61a3585e625350abe8f3500c66734f9426a34cc12b634a85e03346cabee344401ed3421f46e340fe6dc33ccde0933be4039339c14a533924459333abcca33214405332042ca331424d132cf450f32731c7c32596b6131b7493431841c2231739bde315fcfa5314741ec30faff2530b5a7a730a95f28307b57d730748fec306555bd305d61bf3051f0f93050d72730499d7b303af15830378bb4301c3500301b51a2301552d12f9f757d2f7077ff2f6376102f5fac832ea997912e931b782e751f232e71a5b02e7043922e4cc1e92e1ffddf2ddc104b2dd615bb2dc49a68
  | 6, 8 => 0x3eed0b6d3eb059f33e96d6093e8750fd3e4cf7f93e4b89733e26948b3e098afa3deeeea03dd50fb43dc55f833d9a27c93d63db5e3d5b82443d508cd43d38b3ed3d18dc803cef0daf3cd910233cb7f8453ca428263c94d8433c699caa3c4e40543bfd31913bcfeef53ba6b5dd3ba04c273b71d4df3b6df7fb3b6bce423b6818073b2b0a9d3b28c1d23b133f053afd692a3afd23253adf3fa83adc66a73a9c9a683a6f93a53a547f923a2f3afa3a1d98473a1a709f39be870839b86827395285c73950982339465c2038f6a34138d325e738355f58382c1e1237f8386737e0009a37cde79f37b58dac3764ef8c3752c90a374878f8372a9f953729c05c370b3b57
  | 6, 9 => 0x46b0fd40468e4a144674dce2466c4d4e4666209f465417d646338f6c462daf7846273e5d4625a08e461d2cfc45dc8d8145d8d67645cfb2b645c70ab4459733f54566e80945448baa44ef5f5e44e48c8d44b15d90449b2f61448ea7324471285144547da544197754440bf39143bd06b743b7739a4398fa5f4391b9cc438880b24386f1964380ce22435a181d430718c442d2e0a9429692e5428496d34277320a426c14e7424fa5db424320fc423bfb63420694b941f92fb741d06c1e41ba7b4a41b760cb41b18825419f8902418d353840cf1e213fbbd1853fa9a0f13f851e853f4a0a253f21fffe3f162f393f057fc93efa72ff3ef7cd9c3ef4a0a73ef2899c
  | 6, 10 => 0x4e7e3d654e4e18234e1bb92d4e19fc474e11a79c4e10109f4e0de3cc4e08dc9b4dccdb544dbc82424da83a984d3139814d13968f4cf47dc54cd5a8d34cb46cdf4caeae034c9566a74c94b2014c31ef514c2aeef84c067c424be64e944ba6bac14b7266994b38b29b4b3137db4b279ae04b03e5874acf19f34ac88bec4abc2d084a9e08d14a9409a14a8168f64a64831c4a5f268f4a4ec00f4a2496634a08829349f61f1b49ba38184995e515498bc0c5496db821491c143148d60bdc48b4861148a92a294863ded24860061a4832244b481dbf69480ea6f147fd92ed47e85348479603774793ef184731a97546ff5dd146ea479546b7fec246b62c8446b4251b
  | 6, 11 => 0x565a8670563a51ce5626c73d5625c89f5619e38e5601bdda55df436f55b58bad5596535d5590eda25575390f556ff8b755362e3c551a2cc8551457805512f23e54e4f1b354ddcc1a54a1ebf05463768e5460e8b75453a178544ebf1b5389d78b532df532532432f852bc4f2c52b15e9c52b0ddfb529ced27529ada145295992752928e3351e1c3e751c8754f519e1344518e0cb9517139cb513a7c3251307d8e511cd19d510d910550f9a19550f14fba50e4226350db0a0c5099de3d5084d2bb5035399a5010022f500522014ff25d8b4f9553574f9403b04f87e7844f36a8fa4f13b5634f11441f4f03fa2e4ef792854ef7528f4ebc03784e9ec8f44e8a6355
  | 6, 12 => 0x5f207ad45f0499395ee7daed5ec605845e7c6bc95e10cc9c5e0f9ac35dffffe75ddc3dc15db115b95d854b205cf7708a5c737ccb5c4b1eb35c2ffecf5c13cb725bf8df445bf3f2be5bd4b5a35b69a3745b5966e95b4a6a2c5ae23bcb5adab0675aab5deb5a95d7b85a8973355a882b585a3e50295a3a34c05a2bfc5f5a1c458d5a1b90895a07824059bcea0059b7c5dd59a5a37959a13d22599aa799598e4c1a598b121a5965ddce5959fbf9594f185b5949caba58e90e9258d73f0d58c372a458bb487358b946d6581fa44157e5053057d54cb357a8c74d57a8497457a065a557739fe0576e7648574ad025573d0018573077e956fea4e556be426f5691f74f
  | 6, 13 => 0x6916acea68e8a24b68a5529a689ec7596853e4746826aeab6814795067d2b18067351caa6732b57067219c706718a5846704328266e928c366acaaf3665b4969664ca8b2663472cc65fb3f706595a3c7656149946523195664fdcbde64f23adc64b0ba19642c95af63edc54f63d33330638a0c1f637fbba363788b3d636bb2776351d3b3634e7a3b633a0c4d62fdedb662c64a3e62bc853c62b2f08e628871af6285f24962774603625fb249625b187962018ee461e393d96199633c6190f0196161de6e61528e27614f3d2a614a4f1d611226aa60e1a5e860df8e6f60bc5df2606bfe98606635a560233cff5f7f8cde5f54f3ab5f507eba5f40a30b5f3bcd5b
  | 6, 14 => 0x727e0865723fd76f72396ec0721937e572104de47206e5e272055ae071f6c46271f5857771c4bba57167d63b70e557e670be76c2705edff6702733177026a4b66fe9974c6fb7d24d6f8cb4286ea190fe6e9aaffb6e8eef096e8d63d46e20cb9a6e111b0c6e0ce8406e0940f46dbd23096db1b9656da8993b6d91828a6d8b489b6d7b1e896d77f5146d676eba6d45504e6d023db56cfeecdb6cf46a376ce020e06ccdcd166c2814d66bbd47696b4fa5226b4bdbc06b34604e6b1c133c6b12047d6ac63d136ab4fc4b6aa1c78b6a84a6306a592d216a333a206a1dc2d66a11d4646a1000f26a0c89e869d158c2699868bc697fe0c56979d133696455c069253ff1
  | 6, 15 => 0x7b9664257b84d4597b6395e07b506fd77aecf1c17aec3c277ae1eb097adafec67ac87f627ab2745c7ab03cba7a68e2b57a4ed0b27a4229387a281aad7a134c4a7a0f48517a0806a079ae7bca796e87d9794e7baa794e323d7904fccc78fd1a2078cea3c078a7bdd077d9f84377cfa8317786a214777d5935771b32f0771968eb770e328a76edac4776dbe08576c53cef76ba91a576b0c82a7689e9877689d41576575b6b7654268e763eda4375dafeab75cd8f66759fbe6d7599fbc27598f6b375583a76752c0ba574e3e54574d18e8574cc496b7458f72e7439b3117430c311742a85a4739ad7cb73805da67344437f732bb7167329465972bb0cb4729c8364
  | 6, 16 => 0x87095b3786a638b386876f318675887c8663bcba864a6bca862a0fc286292d51862489c38602c54d85ec493485d1fcbe85a0bd70845425a08449c5d884013ee583a19a2d835595f6834534f0833d8da8831acfd782ed4aff829f8fb4828b6803826a0361824b0184821294d1817b0ff2816493d9814f6b86814a0f6b81205ee98107a05580af1faa80538a1c804652f77fe6bc2b7fe2577f7fbe94af7f62b4217f17c1d87f0ca7ae7f0206b27eef1c8f7ecde09b7ecb957d7e2157027e050aab7df175d97dd631057dcfb63b7db8a3807d6999657d5226577cf540ed7cf0cbe37ccd03947ccb5cd67cc6c9a57cb1d1a97c7887547c58bb5b7c1ba1ea7baff10b
  | 6, 17 => 0x927d8a18925650e191d7e4ca91cbeb6091b5f40891b409b19198aa71916c85bd91562de8914684f79136cd7f90d1eba090798cc4902dcd7c900b01e58fcd28168fbdd8338f6ec3e68f44f7a18f27155b8e862e478e540a8d8e49728b8e4828b88e37bdda8e1fa7538e120e2d8e0acc618dee99e78dce9b868dc36a378d43708f8d33799a8d28a1438cdc54a18ca8917b8c322c8f8c29a0438c1121ce8c0fe4ea8bf4a0168ba6cd838a9f60008a877a328a58a8848a3f50468a05598489c6fab789c0735d89bd03a7897f07d88934d3db8926020a88ea68a188bd4e9f883f3c5b87fe801e87b6635487a2f95b87848a61876f91f78762c3e2872dcb3c872368d0
  | 6, 18 => 0x9c8bb0799c888f039c7d44389c1938909bf45d1d9bc529e79bae728c9b77b64a9b65214d9b6396949b3f24359ae2fb339a836fa49a8045109a792b919a1fd6439a1839aa99c2fb3c99abb96b999ddcd299454893992db4d99919a1fe9913e143990507cd98ff27d998da84b098cbe07998aa4ed798a08e689852912b98367241980908009807e41597c42f5197bd25b697b7a722978de3b6976ca7c2975633629750f7ba97276cfd96dd6bf296bc75a69653a0bb96185dde9615529695f0ed7e95ec788d95dc025b95a07ec595940814956c20ec956590cc94246b8d93e8cf36937b4c7c93762c7e9365dd17934bd77f9346436093299b6992c6e1d492a390a8
  | 6, 19 => 0xa8e73a75a8c52d0da892be35a84f624da84b4d93a835d8cba8076183a7e5cfe1a7bae2b5a78784baa75381a5a750ed71a749e656a7428cbfa7402bfda724f56ea723a7c0a6e839b2a6a73267a62b0efea5f7f6b0a5be277ea5823c0da57aa85ca5010919a4e38ca9a4afe8f5a4aa36bba4637443a45f851aa437aad2a3e855aea36816dea3633437a29da793a27d3e93a2209275a171ee6fa1704155a11365d4a0f4ebbfa0de0382a0d98e91a0724e899fd7adf39fcd9ae59fcc92639fbc9ef99f2fe67d9f2808da9f21e36f9ebd6f0c9e9b53f69e7abbdc9e0de6089df55c499dbe25049da528499d908bc99d4d8f379d3204329cf2ee639cdf2a1f9cb07d78
  | 6, 20 => 0xb7c613c9b7965c42b6b996e1b6856760b63c4891b626eda6b625d094b60b84aeb548be64b511444eb4e52d70b46a9230b3dad92ab3b84120b387219cb37f8503b371c3aab358aa54b319b06bb2bbf311b2b25d85b27df39bb278f906b26e631ab25a633eb1ef0574b1c3f57bb1baf451b17c27ddb17a1931b1318e40b0f29158b05ee0eeb0515d2bb0306cc9af7a2840af21df34ae962dd4ae5595faae4e019eae454b41ae1be28dae13af7fad675019ad54fc4face629e6ac978613ac874a7fac1e24faabd43452aba8b76eab8fffa3ab72b79cab57b8ffab45e697aae11617aa9d4564aa2fb46daa2d4474aa0e7879aa0e2f0caa0107c6a94c0af5a90e732d
  | 6, 21 => 0xc6f234e7c5d05ce5c5626eb0c53d8c08c51f3eaec4f818f7c46fc49dc451c069c449e0cac43e713ac4117ec3c2c07ae9c2a7d97cc2894aaec14bd1b0c0ec8517c0dab955c0bda2e7c0a50120c0619c74c0492408c009c46dbfa54e06bf79591dbf452da0bf405a75becb223bbe78a512be6e3ba0be3d9487be35f7eebe108a12be0e13d2bdf8ab5dbd7bdb4ebd4daf73bd438b0cbcecec48bcde0249bcc168acbcb49ce5bca2d123bc5c9e7bbc15134cbc08e257bb4fae9bbb4454a6babd4f92ba933a09ba88da41ba5db8c6b9e8d267b9e776a5b9d5aae3b9c6c625b98a0a69b9844959b95db8ebb949b016b8c4bbbeb842a10db81c3909b8128e84b805bcf0
  | 6, 22 => 0xda36196ed9ff439dd9e55a38d9530fb2d900639bd78115e9d7706210d75bfec9d7277a13d693881ad64238dcd6287913d5f9e264d5dc1de8d57680fad548dea0d524eea6d509ca51d4cd3261d4b0e41dd48c2794d4848afbd40006c2d3c64d6fd32cd990d2ef91e1d2e23556d0e16834d0bb0030d0a48417d043837fd0280621d0226ba1cff923f1cfd41006cf8a5a30cf4cbd80cf4b77eecf1b7eedcec7020acec1e1d5ce67dc86ce6040c5cde81acbcd99ae56cd8a7836cd7e9509cd269ed9ccec48a3cc2dfcbccb4a73f6cb48e83bca6c3ca8ca4432e0ca1aef04c9bf24a8c93e3c83c8ac770cc8a95816c804d00fc7fd3376c7ca7d42c787001dc762af4e
  | 6, 23 => 0xf29e0ac4f1c92560f164c3dff0b57935f06b10baef3f28ffeece10a1eea3818fee109c96edd570abedd4f3aaed54e805eccfa714ecc9bbcdec16c0f4eba23452eb6a31beeb31d59aeab6e3a6ea95a7b2ea28b5cbe9ee8048e9913a99e8bd0804e8bc47dce8861098e86a94b3e864dc9ce84f650fe8447054e82bf0c9e7ea3f15e7e5fc7be5efe1c4e5cd0bbae574bf9ce4e47840e4783defe4780461e418a723e4045199e3f4c537e3eeff18e35cd0e7e34654cee2f0ff60e2a11c56e249e085e22676d4e1fd487de1f74447e19a0c00e128b85ee12349bce0dc44c2e0c01248e026b4b2dfff255dde9890adde01ee93dcd82b7ddcbcbfbbdc503b08da87dbb5
  | 6, 24 => 0xff34b605fe617804fe2e3715fcea5421fcdfa76dfc8fb34dfc8a108efbda8445fbc2ce4bfac9e0cefa8c0fccfa539c1ffa483469fa1139a2f7f87894f72fb610f65c875bf6062c82f5bb8eaef5744e06f4c6adedf47d9263f43885fff3829f75f2f59253f2baf216
  | 7, 0 => 0x208b2880204879841f7033c91f1124c81eb3ccb41e8492181db20a241c1e1e601bb76bd81a0ea87f19fcdcbd19ba1ec419898e1c17fdb4a717ed45a31720d1bf16cbddfb16a3bbb0167dd83815118c4414bc681a14b23fdf13df72fa13a6b6dd137fdc2e12a80b8812a2c9fe11722359115886ef0ffda3820f49110e0f1082c50e7023560dff79080d8a78630d2f80320d066b980ca19b180bf0396e0ba2fd160b101f820a53b1a809e86dfb09c790d60912d0dc07f750fe06fa6a9606a6168f069e79f60641460f0639a9760612cec705a96de7058fe465058847cc05616d1d053fdb7b0514ee4f049d523e0352024a0301517902a510990144182d008b727d
  | 7, 1 => 0x43aa6ef042be05b742b403ca41f1931e41de6b4440c3c81340899712407063f93f51e5453f144ed93d9a27c93d3837b33c699caa3c62f9e53be104923b28c1d23afda5203adc66a7399bc38338551ee13815205b380f406737bdd50337ba67653752c90a374878f8365ed8e43654b14c3645a9003602a4dc35fb084335d42d943587aec6349424f733214405316976a1312b9b1430e710b830dc03ee30d6ffe230499d7b2f9f757d2f41e4922d8211bb2d532f8b2c267a9e2ba0e59d2b3f99ab2ac1145c2a8e380129ce8d8629af788e294a298929116a51287d5e912835f8ce282fd156267d03492616333a246b0ba3242e517f23941d5b22bc7a4a21de4b08
  | 7, 2 => 0x7167d63b6e9aaffb6dfce96c6d77f5146d13ab906cf5da636ce020e06ccdcd166bf371d96bca2ef06b2fc32c6a9a7a286975341168cf3d366837ce9a67d2fe1a6779fa3d675f6d7267219c70662cdfd1624070e56199633c60e5074d604338f9603106125f507eba5ec168625c83587a5b639d4559285e395916ad9958310c38573d0018573077e95507063354e4f1b354ddcc1a5494817d547fcbb95406ddd253e31fd3520a4c4050ae33c74ff25d8b4fd121974f66dc0f4f45f8dd4f36a8fa4dccdb544cbc41564c7768a74b8a6aaa4b82ce114b0f74944a9c291149ad0c0e47fb747d47e3055c47971c9c4626621545e89c5645dc8d8145812a0a449ae759
  | 7, 3 => 0xa3e855aea3c02c39a38149f7a37fac28a0d98e919fa9b1759cdf2a1f9befbffb994ca46b98cdbe3e98cbe07998c5d9dc98367241964cb5f79560f3aa951c7dbf935188d7928010ea8f1154ce8eb098a68db76d598ba6cd838a2872cb89bd03a78945e209875596cd86a4ad4986a4352385ca60258594a18a855cdd6b84db3f7784546d548387b1bc828b6803819f81f980538a1c7fa40e6c7f1f75fe7ec1478a7df175d97dd631057cb1d1a97c7db6987c3a39737c1ba1ea7b0c15be7b00d6f17ac87f62794e7baa7946e4da78fd1a207857196b77c0b9cb759fbe6d748120a374126c667402646c73d4318673740099733781897234d19e71f6c46271c84d1a
  | 7, 4 => 0xeba23452e5543860e35cd0e7e34b7d3be3477942e34654cee2354b11e0afa190dcbcbfbbda20d53fd975ad84d8bda17ad6b34f7ad5fa3812d4ab1eebd4683e24d3887c6dd344bad9d182b960d08351f3cfd813ffcf937a5acf0cd2a7cec1e1d5cc3fac67cb5b9228cae5c4f2c88e6be8c72b645cc6d3dccdc400a038c20ac5b3bfd1519dbd5bebfebd52b618bc20111eb9c6c625b98a0a69b7e37ecfb751b9acb6f4b333b587319eb2ce1606b2bccb01b26e631ab1c4b535afefa4c1ae962dd4ae3515a6ac3f49b5abc90794ab028499aa2fb46daa0e7879a8d480a0a892be35a835d8cba8076183a7be4e76a7a8cba9a6c6be5fa568b28ba56115f2a53a3b43
  | 7, 5 => 0xff78601ffcffa936fc4d7feafaa79ad1fa8c0fccf94e68b7f75d2e2ff72122fdf3adac55f2bf9c66
  | 8, 0 => 0xe2354b11d975ad84cec1e1d5cb56f506a7be4e769836724186a435237f3856a27bde9db26bca2ef067219c703c6da0a33c08d0233b576e792c66de4128b59dc214f99a1c1016d69b0bf0396e058fe465058847cc05616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff000005f00fff00000ff00f5f50000f555f0f000000000cccc0000ccccaaaa0000aaaa0ff000000ff000000000ffff
  | 0, 1 => 0xf0f00000fffff000000ff00f0f00000c000cfcf0000cfcf5f0000005f000f0f0000fffff00f0000f00f0aaa00000aaa
  | 0, 2 => 0xcccc00000000aa550000aa55f0f00000f000cccc0000fcccffff00000000a5a50000a5a5333300003333333300000000
  | 0, 3 => 0xf5550000f555f0f000000a0ac0c000000000a0ff0000a0ff555500005555f0f000000f0f00ff000000fff0f00000f0f0
  | 0, 4 => 0xccc00000ccc0f0f00000f5f5aaaa00005555f0ff0000a0fffafa0000faaacccc0000fffff0f00000a0a0c0c00000a0a0
  | 0, 5 => 0xf0f00000a000ffaa0000ffaa0a0000000a00f0f00000f0a0c0c00000c0c0ff00000000ffcccc0000ccffcccc0000eeee
  | 0, 6 => 0xcccc0000cfcf55aa000055aafafa0000fafacdcd0000cdcd0f0f00000f0ff0ff000000fffff000000000cccc0000aaaa
  | 0, 7 => 0xafa00000aaa0a0a00000a0aaaaa00000a0a0f0f00005f5fcece00000a0affa00000ffa00a0a00000aaaa0af0000a0ff
  | 0, 8 => 0xcccc0000fcfccfcf00000f0fffff00000505caca00000a0afff00000ffa0fff000000f00f0000000f000ff0000000f00
  | 0, 9 => 0x30300000303055ff000055ffcccf0000cccf005f0000005fffff0000ff00ffff00000f0fcccc0000ffaac0c00000f0f0
  | 0, 10 => 0xcccc00000808a0a00000a0a0fffa00000000cccf0000ccfffff00000fff0cccc0000c0c0303000002020faaa0000aaaa
  | 0, 11 => 0xaaff0000aaff00aa000000aa0f0a00000f0ac8c80000c888fafa0000aaaa5f5f00005f5f333000003330ffff0000000f
  | 0, 12 => 0x5555ffff00000f00f0f00000f0c0faaa0000faaaffff0000aaaaaaaa00000000ffff0000ffa0ffa000000000
  | 0, 13 => 0xf0a00000f0a0cccc0000cc0000000000fafafaf00000000000000000fffafafa00000000f0c00000f0c0aa000000aa00
  | 0, 14 => 0xc0c00000f0c0cfcf0000cccccccc00005555333300003300fcfc00000000ffff00005555ff0000000000fffa0000fffa
  | 0, 15 => 0xefef0000efef8a8a00008a8a000f0000000f000f000000ffcccc0000cc0cf0ff0000f0ff00f0000000f000000000fff0
  | 1, 0 => 0x5a5a00005a5acccc0000ccc0ff550000ff55550000005500313100003131cccc000000ccf5f00000f5f0c8c80000c8c8
  | 1, 1 => 0x3333000032320f0000005f00cccc0000ccfc0fff00000fff0f0000000f00a0f00000a0f00f5f00000f5fa0000000a000
  | 1, 2 => 0xffff00008a8af5f50000f5f5cfcf00000000cccc0000c000c0cc0000c0cc00000000f0f0cccc0000c8c8c8c80000fafa
  | 1, 3 => 0xffff0000a0a0000000000f0000000000fcfc333300000303fa000000fa00005500000055faa00000faa000000000faf0
  | 1, 4 => 0xffff0000ccccffff0000f000cccc0000000c0f0f00000f3fffff0000a000f0f00000f0f5ffff00000a0a323200003232
  | 1, 5 => 0xffff00000fffcfcf0000cfffaaa00000aa00ccc80000ccc8f0ff00000000050500005555f5f500000000ff000000fff0
  | 1, 6 => 0xafaf0000afafcccc00000c0cffaa00000000cfcc0000cfccaaaa0000fafa00000000a0a0cccc0000ffeefaf00000faf0
  | 1, 7 => 0xfefe00000000fafa00000a0ac0c000008000ccc00000cc8000000000f5f5c0c0000080800f0f00000f00cece0000cece
  | 1, 8 => 0xf0f00000f0ffc0c00000c0cccccc0000cc80000f0000ffff000000005f5f0f000000ffffffee00000000f0e00000f0e0
  | 1, 9 => 0xf0ff333300002222ccc00000fff0050500000505cdcd0000ddddcccc0000888800ff00000fffffff00000303
  | 1, 10 => 0xffaaffff00000055ccc000000000f0f00000e0000a0a0000ffffcccc0000cc880f0c00000f0cffff00000f0c
  | 1, 11 => 0xffff00000003aafa0000aaaaffff00000a00ff300000ff30300000003000ffff0000050fffff00000e0e0f0f00000a0a
  | 1, 12 => 0xcdcd00000505aaa00000aaa0ffff0000ffaaff000000aa00333300000033c0c00000c0f0505000005050055500000555
  | 1, 13 => 0xc5c50000c5c5ffff00000005cccd0000cccdaaaa0000faaa000000000f0fffff0000fafaff0f0000ff0ff0f00000fff0
  | 1, 14 => 0xcccc000088000f000000fff00f0f00000a00cccc0000ff00ff000000f000f0000000a000555500000000333300003030
  | 1, 15 => 0xe0e00000e0e000000000fffcffff0000f0f0afaf0000aaaacccc0000ddddcfcf00008f8ff5f500005555cfce0000cfce
  | 2, 0 => 0xfffa0000ffaa303300003033333300002200c4c40000c4c4cccc0000ffccffff0000afaff0a00000a0a0cccc0000fffc
  | 2, 1 => 0xffc0c00000e0e0cccc00008c8cfaaa00000000cccc0000fefeffcf0000ffcfcf000000cf00f0f50000f0f5
  | 2, 2 => 0xcfcf0000cfcccdcf0000cdcfcfcf0000cf0fff000000a000caca0000cacaf0500000f050f0fa00000000cccc0000f0f0
  | 2, 3 => 0xcfcf00008a8acccc0000cccfc8c00000c8c0cccc00008080c0cc000000000f0f00000000c0c00000cfcff0f30000f0f3
  | 2, 4 => 0xf0f00000f5ff0f0f00000f5fcfcf0000dfdf0f1f00000f1fffff0000cfcfcccc00004400cfcc00000000333300001111
  | 2, 5 => 0xf5f500000505fffc00000000ff000000ffa0cccc0000dfdf3f3f00000f0fffff00000f0affff0000fff0cccc000000c0
  | 2, 6 => 0xffff0000f0a0f5000000f500f0e000000000a0a00000a000e0000000e000c4c00000c4c0cfcc00000f000f3f00000f3f
  | 2, 7 => 0xc0c00000c080ffec00000000fa000000aa000505000005550f0f00000e0ef0f00000f0f3cfcf0000ceceffcc0000ffcc
  | 2, 8 => 0xff200000ff20faf00000aa000f0f00005ffff0f00000f0e0ffaa0000f0a0f3f300000303cccc0000444400000000ff00
  | 2, 9 => 0xaaaa323000003230ffff0000f0ffffff0000aa00aa000000a000333300003000ffff000000ffcfcc0000cccc
  | 2, 10 => 0x333200003332cccc0000eeccc8c800000000faea0000faea0f0f00000f0ac0c00000c0ffcccc0000ddfff0f10000f0f1
  | 2, 11 => 0x50f0000050fc0c00000c000ffff000000110f0e00000f0ecdcd0000cfcff0f00000e0c0cccc00000f0f00000000ffee
  | 2, 12 => 0xfcfc0000fcfcaaaa0000a0a0aaaa0000aa0000ee000000eececc0000cecccccc0000ccdde0c00000e0c0333300003322
  | 2, 13 => 0xecec0000ececdd000000dd00fffc0000fffc554400005544dddd0000dddd030300000303dcdc0000dcdcffaa0000ff00
  | 2, 14 => 0xeeee0000eeeefccc0000fcccddcc0000ddccfc000000fc0000a0000000a0fff00000f0f0ffff0000ffccffff0000fc00
  | 2, 15 => 0xaaff00000000ffff000000aa101000001010ff000000ff55feaa0000feaa00f000000000ccff0000ccffffee0000ffee
  | 3, 0 => 0xffec0000ffecff0f00000000fac80000fac8eecc0000eecc033300000333ffff00005500aaaa0000ffaa545400005454
  | 3, 1 => 0xff000000ffaaffaa0000aaaaf0f00000fafaee000000ee000000000000f0c0f00000c0f0a0a000000000ffff0000eecc
  | 3, 2 => 0xaabb0000aabbffe00000ffe0a8a80000a8a8ff030000ff03000f00000f0feeee0000e0e0ffff00005050eccc0000eccc
  | 3, 3 => 0x55ffff500000ff50afaa0000afaa005000000050ffff0000faaa00ff000000f0ffff0000e0e0f0f000005050
  | 3, 4 => 0xffff000000f0ffaa0000ffa0111100001111ffff0000aa880055000055550a0a00000000ffcc0000fcccccfc0000ccfc
  | 3, 5 => 0xffff0000fa00af0f0000af0ffefe0000fefeffff0000fffc000000000303aa880000aa88f0fa0000f0fa00000000aa00
  | 3, 6 => 0xaaaf0000aaafafaf00000f0feeec0000eeecaaff0000aaaa00fa000000faf0ff0000f0f0555500005050fcfc0000fc00
  | 3, 7 => 0xffa00000a0a0fca80000fca800000000000f01010000010100ff00000000ffff0000ecec113300001133aafa0000aafa
  | 3, 8 => 0xfff00000faf0fefc0000fefcfcfc0000ecec003300000033ff000000ff0fffff0000ffee00000000005550f0000050f0
  | 3, 9 => 0x3300ff000000aafafa0000f0f0ffaf0000ffafff0000005500fffe0000fffefcfc0000fcccccee0000ccee
  | 3, 10 => 0xfcec0000fcecfef00000fef0555000005550eeee0000eeccffff0000eeeeaa0a0000aa0af0f0000000f0ffcc0000aa88
  | 3, 11 => 0xf0a00000f000555500005500fafa0000fa00ffff0000303000aa00000000fffa0000fff0aa0000000000ffff0000fcfc
  | 3, 12 => 0xccdd0000ccdd001100000011ffff0000fffaffff00000033ffff0000faf0000500000005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x707806024070100612402074040b40200c381b40d00c04194098602e1640705428024098382411407008200f4070341802401808160a40480c040040301006084038100602403014080340180802004
  | 4, 0, 1 => 0x980c3601417010062d4070b044024098244e024098605616415060520240707c081d407084500240989c04014070980625412010060240708c30224070102e0840205c041c407084400240707c060a4
  | 4, 0, 2 => 0x7088040f40986006164098242e024070d4421040701056084020ac041c40985c04014098386812418824060241500c043340708c2a22409824061b419054060241880c040140708460024070bc44024
  | 4, 0, 3 => 0x700c7a3c409824060240701076024098e80612409824560240c010063640307c08034098ac0401403010063940c00c4a194108082019407010060840200c043840200c041c4070686e024098606c114
  | 4, 0, 4 => 0x980c6c3340701006394070840625407010220840701088024020083811410888041940c010061642188404104098602c1142110406024070d4422242005406024070843610407010063f41d010063e4
  | 4, 0, 5 => 0x986056364070bc04104070b0041040706092024098602e3640c00c2c00407084900240980c2c334070848e02407084441b40200c04014021180419422838061240c00c6c00409808220142186004104
  | 5, 0, 0 => 0x1d0103a022b284c1c220d8cd41c351081006a55299040602509838305401284ca641290094260e10808a2a13071400633509838420227a84c5c03270cd494040180832a1307134043350986006022629281c46010cd496310a80c04a4a0709c04335
  | 5, 0, 1 => 0x999406020ca86052020c8014260e320ac66a63070b0066250988c30030ca92c1c02080cd4c2600c00c04a130197c665e50701006022ea84c1c230c17141c5b0c01018a060200c045a50990c420301284c1c180d9654b0532080c04a130715c04335
  | 5, 0, 2 => 0xc00c041936a838d8180186d41c180606c00a13070d0363350306008540128383003011ad41c5b3500c66a2e0c010d0115021a406020ca84c1c151586d426530a80c04a2e0c0acd000507098066233a9981c0c010cd4260e32060a4a450706056025
  | 5, 0, 3 => 0x700c04333c28383077010014940e0c1d804a1307060ea025098e8300208a84c1c023a0cd4260e11854dca53399040602539038d41801a92ce2230c00d4620e0c008b2a13381bc066850990c302b01284cdc0219865430040113c32a3a1a81006565
  | 5, 0, 4 => 0x4c30031b204c1c184106d41c810200c36a0e0210500025070b006020028386a040e9594260e0c00c2ca13071fcfc33525038061b19a84c822b011f54084101808f8a4a07060f60253d01006023ca84ca66420845426180187036a131080822195
  | 5, 0, 5 => 0x9838308d0129141c18400094c603310cc32a130300c048c50200c048b0ca84c300c0d865408030122832a13070ac0489509838300309283806024402941c733206006a13070d406875298c4c81801a84c308601065426850c0ad08a130706004835
  | 5, 0, 6 => 0x98b8066819a8001c04230090260e1a9589ea1307085220250706120020028382e1b198014a6042080822a4a070601802509838300247a8b83003270014a6411580800a0e0c134040050980c043c4728385e030100141c5b021bc06a030115814195
  | 5, 0, 7 => 0x98b9321801a83830041480941c640c0ac00a0e0c00c049854b838300c01284c5c18371a14263a3206006a130716d2c0350c00cbe5e00284d2a0219865426184a00832a130724c04335098b006020ca84ca6411386d41c181586d24a13070d4de175
  | 5, 0, 8 => 0x1808661900284c1c151380941c04018093ca0e02030043e5071a8302b0da838b67a0200d41c180186d3aa1307009383350994cc8180ba8380880010cd426030102c66a0e32060081151703808031f284d361801a6941c352b04400a0401808667c5
  | 5, 0, 9 => 0x53038c80401a9601c1852809426181106c32a0e0c054041050985c36330ca84c1c03012915460e0200c04a1307288060250708c2a03002a841c182b80941c6a4b00c04a0e0c01004a05098609a020ca84c5e030106553e0e0200c36a000705444024
  | 5, 0, 10 => 0x706008270da98c1c04018f9426352b04432aab0c00c3619525038302201284cc818158654260e4b00d54a210200c04195250382e0219a92c300208065426180b80838a0e5480c363355403830220128e83004018094a6312089c04aa7070d442035
  | 5, 0, 11 => 0x18838301b08a84c4615018654260e570081ea1329904dc02517060080356a96cd418018654260e0c0dc04a13170615868509838301704284c1c230a97141c960205c04a0e0210406025098b9361815aa8406021986540c640210406a0e0200cb41b5
  | 5, 0, 12 => 0x17060066800292830030d86556a0e1080c04a13071b8040f50983830b40da86006020c9e141c6a0c20036a0e0c00d66b2522838300301284c1c64018cd4260e0c2c404a130c008e8195098b9600319a83850021980141c040180838aaf0705406025
  | 5, 0, 13 => 0x98386a215d284c1c030dae5426430c00c04a0e0200c0408531838304701284c1cb85b8f94260e0c008a2a132988c30035259c4461501a84d6c021986541c040e80910a6307084440253d00c040a0ca84c1c35489594260e0a80c36a1307190306e5
  | 5, 0, 14 => 0x2503830b60da84c5c9b0c2014264101808faa13071483633525038044f19a8380803010cd41cbe018087ca0e0c00938005098385ebd0128600602058014081d0115832a130308c300350983842bc01294c62410186d4c6532080cc4a0e0c00c36bb5
  | 5, 0, 15 => 0x50838300208a8380817011694263a0c31404a350200cac195299040602622aac30170106541c040180986a0e0180866c256083980030128397e350195941c260186c00a0e01809180a50990cb62101a8182a040186d430170d86400a132990558025
  | 5, 1, 0 => 0x994cde2701284c86186500941c040180992a060200c048b5071cc061b19a83806621999d4c60e3500cacac8070601802507060061b49284ca6410b86d4260e63b1804a0e0210436115098e8de2b0128101802198654c60e0c12004a532080c04005
  | 5, 1, 1 => 0x5388406020ca84c3002670654cc0e0180972a13298b006025098386a031e29283017010654260e2380866a13070619a0252500822330ca8386a6a0b9594260e0b95998a0e3206006005098383e0319a8b96018018014260e2d86196a0e018081e005
  | 5, 1, 2 => 0x7010361119a86050020c80141c2b0d8cc00ad6070602e0250706042220128c41c416a8094260e6a00c04a131d00c3633507060061b69a84c1c156900941c730c03004a0e0200c04d1568038060219a83830030133d4260e0b80972a13030b006025
  | 5, 1, 3 => 0x9b7030026da84ca6640c0ad4aa0e3780c04a4b298600410522838065666284c1c48010cd5b40e0c00c04a13030bc060256c83830030129e8081d010654260e0c32d54ac107060061b5098386a6f15a84c1c0208b6141c180b809aea13018081e195
  | 5, 1, 4 => 0x18839aa0219a838081d01231426215d00832a132988c2a03509860a41b0ca9c81c5b0c00d430040180832a130c00dbc195098386a0309284c1c031e0f94262b0d8cc32a0e0104466925259c4060207ab741c03010cd426533780c36a131d06018025
  | 5, 1, 5 => 0x9838302b0428392c04158094260e0c38804a13071ec0433507010d2030da84c1c967084541c6a0104466a130700c66e052503830520128383e180180141c045a00866a3a2d8600803509838ca030dab7c1c18018094940e1580866a130c0ac041c5
  | 5, 1, 6 => 0x98e830220128e830030d8015d40e1080cc4a131d05c0433509ba4041145a9c81c1801aa941ce80180924a0e1a80cb400509838dc1b19a84c1c18738094262e01b9866ae572060066250200c04880ca8380602050f94260e0c009c6a53189bc06025
  | 5, 1, 7 => 0x719008032b284c3047010654260e0600866a0e0200c04d85071180433002838c8042085d4267a0a80c04a0e13808660050983830ed01284c1c210d84545c043780cd0a130200c040b539860061b0ca86006620c99d41c1801bb000a040180832eb5
  | 5, 1, 8 => 0x3903806f119a84c1c090180942603010f032a0e01958360a507010820355284c6a032d0654260e013c066a0e021bc04115098d4061c2b2838de2b0100141c180113d24a0e0200c368b50983830ef012bb81c180180941c1f0200c36a13070610c1b5
  | 5, 1, 9 => 0x31838300c31284c301734269556181580832a130708c30175250e8300301284c5c18018d94260e0c25036a0602030043350991804330ca860081b0886542627010cc32a0e3888c2a0350c0ac36190028186a0401959426092080c04a1321bc806025
  | 5, 1, 10 => 0x98398e0208a9281c180e8094260e0c008b2a13070bdee0250706006027b284c1c03013d541c210180964a0e0c09c047850701056022d292c1c187a00941c1801b8000a0e3d01004115070d44456002bcc0803010654266f1580832a130c12004195
  | 5, 1, 11 => 0x18861aa020ca84c1c0c0134541c35350acaca0e5580c0433574810060245a8e83017010014260e7c80c66a0e118108203507190086f01a86004110ca494260e7c00866a2e0c00dcc005098386a6f01a8383017011b542653208ac36a13070609a1b5
  | 5, 1, 12 => 0x9818c81801a84c3076010655420e0186c66a0e02074043e507060180200284c0c030103d4261801b8032a0e23808669250983806fc1f283830fb3119d4260e0c3e804a4a0c0ac04195098b9800334284ca6640c00d41c210200c36a4b0706036105
  | 5, 1, 13 => 0x7204080301284c1c358080d400130c00c2c80e1080c049250983831000129281c03010cd41cbf7f80c04a130c1b8361950706006027f28c41c182680941c040b80916a13070ac04b950180814330ca84c061b198655fa0e0d00c04a13170604e685
  | 5, 1, 14 => 0x983858d201284c7441158096040e018f466a1307200accc50c010a8023e28c406021986545cb50c05cd0ae507060041054b838060219a84c300c010654960e1100866a0e4b0100602550838300c01284c1c2c0b8094940e0c1b804a181380832005
  | 5, 1, 15 => 0x3906006f10ca84c86210104541cc70200c04a13170602e4e55303830020829281802198654260e1785c04a1307055000250986004f00ca8383103012494260e0f81006a130c008224c50985406023e284c1c6f5600941c040e95836a130c2e804195
  | 5, 2, 0 => 0x994c2a0208a9281cca010cd4260e320604ea180200c367c509838300282a838e2030103d426180b97cbca1307191800350983830930da84c5c187b9a145c18019a014a060200c048850706028020028b8d49b0c00d4263a2d80caca130741036335
  | 5, 2, 1 => 0x701006022d2838c804208ad426f90c00c32a311706006685070118003012c1c300401ab5426431600c04a130700a0c3350983846150ba860061b0c8014260e06009b0a4a070612a025508382e0219a84c1c030933141c37010cc00a0e0c011001b5
  | 5, 2, 2 => 0x29bcc0803012838080c0115955e0e018081ea532080c040a50994c82030da84c1c5b060cd54e0e1080c36a1823808329250207404330ca838180219a4941c960206c22a0e0c0108c0250994c0411462838044f19801426702080dcca0e1a80cac925
  | 5, 2, 3 => 0x98b8d01119a838c81801829494180180832a0e350300433509c28310901298c1c260198941c180215004a131d0d430805099049a023ea83830280d8014840e0180866a0e1a9a8065650c010060226284c1d081580940004018083881303104061b5
  | 5, 2, 4 => 0x994c3003702838c90c0c05d41c350205caca1317061a468509ba4180245a9281cb4010cd4260e0285406a4b0c088041950983806025ca84c302b342694260e0c0ec04a130113c661950706216020028001c040182101c188206c00a431081006025
  | 5, 2, 5 => 0x9a1430032fa84c0c030d8cd426188206c32a0e1300c0400518838c81801a8b830040e9a14260e10ae836a4b15060060257e8b80803342838440219a494b00e0180866a63071a80633507060560236a80822330c8014aa0e0180866a061890406025
  | 5, 2, 6 => 0x200cac1b0ca84c1c29010cd426260180832a1317060d04f509860064e4d284c0c180600940c040180918a1811008330f507010560245a84c1c18870094a6040180918a0e1a8840600509838de036629281c03013614940e8680866a130c00c2c9a5
  | 5, 2, 7 => 0x706220024928b80803340cd45c7a0200c04a2e0c1a02200515060060287a84c1c2c158094260e320602ea4a0716c06335098b960180baaa430030106541c3501958daa130705c040f522838300208a84c1c501080d4260e3204466a130c00a0c195
  | 5, 2, 8 => 0x990404113ea84c5c18159394263a0c1b804a1307062260257e838c80401a9e806023c8014260e178ac04a31071044e02507012240301284c86180104541c5b4b01006a180113c32005098d442030ca8e86a032b0014260e0128066b110c00c04195
  | 5, 2, 9 => 0x50838560219a839e6040186d41d180200c04a0e4b01006aa50983a2e0219aa9c8621018094d4030115832a4a7480c048b55a838580301284c1c188b009426850c21022a130745404335098386a5608284c1c270d8cd41d140200c04a0e32060081d5
  | 5, 2, 10 => 0x70605202002b20300301065408170115832a310709c043353188406620ca86044020ca494b0180180832a63350600619509838461515a95430030106541c18020dc04aa10700c051a509838c81827a8380817012214260e0c46404a13031bc06025
  | 5, 2, 11 => 0x98b8311d34284c74188e009496530c08804aab0c46c041950706004a00029280c180180941c1801808daa7a0200c36195071a8301b08a84c5c21019a14260e133ec04a1332104067d51883830d50da838c804018cd41c640c04400a130c00cd09a5
  | 5, 2, 12 => 0x301006021f284c1c188f00941c181386c00a042080c047d50999030110ca83882030131141c1f0210406a130c0a404195098e830170da88406020c80141c041b809d6a1321885740250308c300401a84c1c350b969486180200c04a000980c04014
  | 5, 2, 13 => 0x9838420267284c1c6f1380941c6a0195998a0e01808ac0a5070d4082b2b28c41c030d8cd408410180916a0e0200c048950c01126020ca83808030122d41c180600814a0e0200c368c542860080342284c5c9b0c0454865b1081006a130747c04335
  | 5, 2, 14 => 0x1883882170128c41c18060094260e3208406a1307062441b5098604e1b0ca84d601801a694260e9080866a13070b006025098b830030b284cc80319a2d4260e5600866a4a07008203350004c1203012038d4150180941c180148000a4b3886052025
  | 5, 2, 15 => 0x98b8186819a84c5cb00c475426430180878a13070609a0252503830460129e80817010654260e1780c04a0e150600602509838301770283806021980141c6a7f80c04a4a070604e02521038080301284c1d1c010cd40c040195836a0e0180866c45
  | 5, 3, 0 => 0x983858ca01284c0602198654260e0180a48b230725404335060086619002a841c03010cd4c8180200c32a0e0210406e05071bc06020528d406560c8014260e3206056a13172c0302b509838560207a8386a04401594262e0c05dcca061601006025
  | 5, 3, 1 => 0x71a8300333a838f4030102942682010cc32a132990500025098e83003662a9c86180180948a0e0186c66b2979810060250986250020ca860061b050654620e0b80866a130749c0602509838060293284c1c21928094000e0d00c0482e4d86008035
  | 5, 3, 2 => 0x9838500219a8c430030d8654260e3206100b29189040602596860060249284c1c189600941c1880008f0a130700a563352583830220da83830020843d6540e0180866a0e1080cc46751901006022b284c0633040654620e3780c04afd0701018025
  | 5, 3, 3 => 0xc00c04196229285c03340cd41c350200caca132999030115098612a020ca81056022b065426185600832a2e3606006685074bc300301283808b40122d4260e1a9bc22a13071a418025110086619002838082b0122165c0e0180866a130719018335
  | 5, 3, 4 => 0x3183806626c284c1c189906d41c233506006a13070d4565a509ba4f40301284c1c5b018f95ca0e0c08804a130d844661950c00c041900284ca6410116541c1823acc04a13074c404335070100602982838080c010cd4260e0c00938a132186174025
  | 5, 3, 5 => 0x7e810061b0caa843003010654260e0c04410a2e0c088d0005071a806021f29281c180b80941c043787404a0e604d4060255303830220128180803014d14940e0104466a0e5a0086600509860041c08a8380933018094940e0127066a1307098061b5
  | 5, 3, 6 => 0x9854dc020ca84c1c354016941c35021bc06a0e3d0103a02525038303701283806026c001426b4010cc32a13172c03003522838303401284c1c030103d45cb03606006a310c05c041955314c08030128383002958014960e0a80820a180207436195
  | 5, 3, 7 => 0xc06c22190029281c180113d494b6010cc32a130c0a004195099e8061b3ca81808030103d4260e1083004a7a020ac0419509838302b70294cc8180200d4940e3200c66a130c06c9e19518838822b01283a6c040186d426185b00832a0e7c81006335
  | 5, 3, 8 => 0x9ae004330ca83808022d04542653321044eaa1072e004335098383125012838c8181100166e0e0200c04aab0c008221950c01006020e283808172b06d4260e1305c04a130300c043350994c82ca0129601c180186d408030d8cc32b2e0c00c04195
  | 5, 3, 9 => 0x7084061b0028386a6a2b04542a0401808f8a130c3ec041950983a740301281006022b0655d2030122c00a130731cdc0250983a72026c28c41c2b010cd406021986524a180203004195098386a210ba83830040182141c040180910a139c42404335
  | 5, 3, 10 => 0x98388c0219a8102e02198655420e0200c04a131080c36195098384e0219a84c1c35061594267a0b808f2a1307060073c5250388e0219a84c74350b9594260e0c06d40a0e5b008669250708cd41501a9281c0c01469494180104432a130700c053b5
  | 5, 3, 11 => 0x298c4c84101aad41c17010cd4260e0c06e40a311d0600602507060049c4928380803010f567c3a0c00c04a13071902a035021bc06020caa981c040186d4260e378ac04af90c010061952503842030128b8300334249427079e86006a58070602e025
  | 5, 3, 12 => 0x7300060200284c1c15018e5426532d90406a13073dc043350994c2a6e0128b830040b9a15822e0c00cd0a13070d4445650706008b401284c1c647f80d4940e0c0ac04a0e0c11c049d51883830270da84c1c2c9f80941c04018085aa0602104061b5
  | 5, 3, 13 => 0x7508300301284c31410d8654940e1a80caca1301040661950983036330ca81808030d8cd4260e0c03004a132999006565070540602a0294cd4410180941c182300800a0e3206006925098386a342b284c42170106541c640210422a4a071d804335
  | 5, 3, 14 => 0x980d6e3e0ca8386a172b0014260e0a80e78aa10700d6e3e509860d0114d283808f20180952e0e0600866a130c00c0401509854060245a838082b2b06d426182300832a130709856025098604e020ca84d8003010654940e0600866a130a80c047d5
  | 5, 3, 15 => 0x9839a40219aad43017010654262e0c1a020a1329990de03525900060219a84c1c187c0094260e15808baa630725808035030c83003012a841c57010cd4260301230faa13070d4422b507060041136a80054180180901c180186d88a0e3206008175
  | 5, 4, 0 => 0x99e856023ca83a1004018094620e0c05c36a130700c0545509861ee020ca860060205065426180186c32a131d0d45656507010041145a84c5c2c019a14260e1b80866a0e0c11c049250983a88030129281c22010cd426432080c04b430701006025
  | 5, 4, 1 => 0x98385e0208ac081c18018f541c182400924a180200cd09a509c1c300334284c8603010cd41c353500cb4a1307054dc1b500038420208204c5c2f019a14260e1a88500a13070b0041151700cd033002928061b198654940e0c00c04a041580866195
  | 5, 4, 2 => 0x70606e0200296cf4040186545c18020acd0aa1070082233509838c82c01a84e8e180113d4262ea306006a13299052802509838061b6c2860441b0c80141c180d00c04a1307190301059703830030da928300c010654262e0c13822a13070d406895
  | 5, 4, 3 => 0x218600602002838060219b3d426181b80832a13072440433507060180249283858040180949417010cc32a130c3480419507068060275a838c8031980141c185880800a130709806025098b8063316a84c1d48010cd41c181100a1eaa1070602e025
  | 5, 4, 4 => 0x705c04334928100602198654264101808f8a1307060054a52503830b4012838c818020ad6920e0a80c04a130c0089e195074d8080301284c1d1d010cd45c180200c9ca42070600602507060084d01290406023e80141c2f0200c04a0e3983004335
  | 5, 4, 5 => 0x980c04333e284c1c18148096980e0c00820a137485c048b5070d500560028c41c181586d430030d86524a0e0200c054b5071e808030da9281c040600941c47010cc00a4a071480433507060280249284c0c180186d5900e0c00c04ae55a86006685
  | 5, 4, 6 => 0x98623a020ca838300359d3d54e0e1780c04a180205c36195299c42a0301284c1c180153941c043785c04b4d070100602507010045627aa9c1c2c018094260ea080866a0e240086600517060080334284c1c210b86d4262e5806022a1307008220f5
  | 5, 4, 7 => 0x99d804330ca838d803010cd430470106400a0e0600866005172c0300401a92856021986541c04018081ea1329990063350c05c04194928383022011b541c040122022aa10706056025250383a0219a84c1d50018094260e0c45c04a6307030c4335
  | 5, 4, 8 => 0x70d4de03002838560219a494260eaa00caca3107060061b50986036100ca86090020c8014260e0c47c04a130700c055350983004330ca84c1c217d80941c353508406a13171bc5668509838315201284c0c150186d494030146832a1307062a2025
  | 5, 4, 9 => 0x70108c0219a84ca64101b814260e108ac36a13748ac048b507062ac0200284c5c18061a141c642080c14a030d8cc32005250392a0219a838e2150186d4a6640c00c00a0e1a9aaaa5650700c04334ea8c41c41010454940e0c00820a0e021044e025
  | 5, 4, 10 => 0x98380602ae284c1c18ad8096540e0c00c04a131706044685098b82e6819a860082b0d8654260ead00c04a13072d004335098383159012838c8150200d41c180180ab0a320c00c047c507010de2b01284c1c180155d6460e0c25404aa70700c040f5
  | 5, 4, 11 => 0x7e83808370128b83017340014940e0c00822a0e0c2d0040052503830024e2838060219a4941c180203004a130706005605098b83003afa9285c18019a14260eaf0081ea130c00c2c68509904061b3ea84c1c18014ad4260e3700972b5d0706006025
  | 5, 4, 12 => 0x98b8305234284c5c2b340cd426180186cf8b070c0100668507010044f19a84c066819a6941c042b06c22a180200c3619507010de03012838096101809426531a9bc06ac10700c043350983842030da84c1d13010cd426e90180916a13172c0de035
  | 5, 4, 13 => 0xb8e618019a14260eb180866a18019a134005a6038302201284c1c18b10094260e0c11804a4a070608e0250983980030128ba8c180200d41c0c0102866a551706006685
  | 6, 0, 0 => 0x380841158094e40e0c01006026098386a18110098260e3201082036070d430030d801800130c00c044c5098383080010cd8260e3880c36336098383002b30459ca130706007656098383003015918260e1a85c04336098b81c18018f98260e1a80cac336318b81c180198994c132990406026
  | 6, 0, 1 => 0x2583830030124994c1307190300360c010065f010658260e0c5a4060260700c041b1980181c180205c046860994ed01801809946130706006026098b81c18560098260e0c0acbe0260004c8621018094260e01adc363364f84c1c180186d827670180866196098382a030143d8260e0c030043e6
  | 6, 0, 2 => 0x4ca615018094260e0c0ac04796098386a181a0098260e38860180260004c1c350b9594265332060820360983830030ddb1826181080c041961d06006022b00182653071903003609860061b7886581c18025ac061b6070600803015a98000e2d81006565098386a6f01809826180600c04196
  | 6, 0, 3 => 0xb804c1c18018098260e4b0602e0260004c0c15018094001307060061b509838300c5b8098260e0186c661960994cc8180180981c18025bc06026170383003010018260e0c5b8061b6098d430030d8658300401808327963184c1c18018f99ca0e0c010060263184c1c350c329ada310706006026
  | 6, 0, 4 => 0x250388203010cd8260e01958663e67e9281c03010cd8000e020ac043350983830022b0418940e1a8600602653038300401809a92132986006026a604c1c187b809826530c00c049a60004c7418010456981307060061b63184c1cca010cd8260e79860a40260983806b7011598262e070602e1b6
  | 6, 0, 5 => 0x7060082b0106d82618018083373609838b621018098260e0c03004196000392c040186d4260e0c06dc2116098bace18019a1800132980c048c509dc8300301065ae2130705406026748380602198018260e0c00c046d6298600841018098a60e0c01006026098382e02198f98004a0700c36335
  | 6, 0, 6 => 0x1281c180600941c180600866006070600803015998260ebb00c04336070d43017010018e0550706006026070d430032b0018c613070602e1b6098383175018098263a0c00c04006075d0300301001800130c00820195098381802310cd8262e0c00c041960001830040186d40c180210406026
  | 6, 0, 7 => 0x4c1c186506d4260e0200c048b60983830416500981c180180924b260716c30040186581c0301158660060004c5c03340cd4263a0c5dc060260994c1c4113809ace1801808320060003830220d8014260e0badc043360994c5c181580981c1820888040064f84c1c180b8098260e0c00c04336
  | 6, 0, 8 => 0x98d430032b0658260e0c00c04c36001981c1801809496a707060061b62584c1c65018098000e3885406025250383003010f98261801808337a60983af203010cd8c6130c00c041962584c1c230c00d8260e0c008d01062d8600803010658277817060066860986004110c97981c180186c014f6
  | 6, 0, 9 => 0x983830410d8458260e0c088041967e84c1c180d84582618060086619607060061b0c8018260e0c2d0060260994ece410180980c180200c04336098382e0219865a5213070610c02609838301701169826710c00c36196098380602440cd826350c05c041960708408030115980003010cc32005
  | 6, 0, 10 => 0x9860077f010658004a0705c04335bf04c3003010658260e0186c66cc6098383003015f580013070845602525038e218018098003a0c0100602509df01c18018098260e0180866eb6098b96a18019a1826030115866196a604c1c180b8098276d071a40602609838302b0119d8260ebd86006026
  | 6, 0, 11 => 0x994c1c410186d8260e1780c0468607060082b0115981c03011a066006c104c1c18018098000e02104060250983830ca010cd81d3d0c010060263904c1c030d8cd81c1801e04040060983830030de018940e0c00d6e026000c83004018094260eb3990300360994c1c27010cd81c181100866006
  | 6, 0, 12 => 0x75d83003010018c6130c328041960983831120186d826532080c041b60983830030134585c0e1a9a830036098b81c1801b3185c0e0200c045660983b0803010cd8c6130700c04d8672a9c1c18018098276807060061b69c0380841018098260e0c00c05836099c136180180980013070606e025
  | 6, 0, 13 => 0x98383002270458001307054061b5098382a41018098260e0c00c04796000b83003340015fa13070540602609e181c03010cd94ca707060060260983a1203010cd8260e0c06c2233600060082b01065542130700c04336250383003010658260ec286006026001141c1801809400130719006335
  | 6, 0, 14 => 0x98386a2b010cd8260e7980c043360c01006020c979800132186006025298c41c186a8098268507060361160980c0468198658260e0c0ac045e609838c8180186d89613070b00602609ba41c18010458262e070602e68609839c8186500981c353500c045660983806022b3318940e01808c4336
  | 6, 0, 15 => 0x2504c1c180186d8260e018087a3367e84c1c52010cd8000e0200c043353184c1c187d8098c60e1a9a8300363184c1c1801b318c60e0200c045660983a8c18018098260e0c09c047d62a8386a1801809a921307060061b6098386a18290098260e0c00c369a609838300c015a981c18bc80c04006
  | 6, 1, 0 => 0x98380602198b5af00e0c010060260004d0a1801a11426531706006e660706008410186d9fa0e0c010061b607060082b011a18960e01808660069c0380803010cd80c0e0a810060260983882ff0180981c180b808320060004c8203011f5427760c00c0419607060060244001826530700c36336
  | 6, 1, 1 => 0x98382a03010cd8941801808661967504c1c18010458a60e0c09c0400617038086f018098260e0c2d004336099c01c03010cd80013070d456565c404c1c1801809ae21307194060260759ce6180186d8278707060060260706008030106d81c180180800eb60004c309301065430030115832006
  | 6, 1, 2 => 0x70608203012498a6310700c043367e83830030124981c731a86006026098383002420458262e07060561b6098383015370098265317060060260994c1c410b8098260e4b060560260994c1c18060098260e0c1a4061b6098380602c48cd800532080c040053903830030d8018267a0180866196
  | 6, 1, 3 => 0x98386a04019598000e32060060050986006020cbad8260e15808663e62584c306e010658261801e28041964f84c1c2101809896130708c2a036098185c1801809826532080c045660706308030100189613018086619609838b6182080d8000e0c00c3692509838060219ae58c61307084061b6
  | 6, 1, 4 => 0x983830030162d8260e0c00c04d860004c1c150b8094260e1a86004a0629838b6180200d8260e0180a343e609838c8182085d81c180200c363360983830030d9f58260e02030043362584c1c18011d18940e0c2d80433609839fe03010cd8262e0c1bc06686098383034013318260e3243030036
  | 6, 1, 5 => 0xc00c04680c8018260e4d80c0433609838c8180b8098278e0700c04336076343003010018260e3206006566748383004018098e4130c00c36196098383017015958260ec600c043360994dd203010cd81c180200c044e600038d4180186d4260e0180918336071a8304101809826530c09c04196
  | 6, 1, 6 => 0x4c1c21018094260e54860061b60986308030106580013070d500565070d4300401045a9213070602e0260983830170126989413070082233609838306f0104581c350c0ac040060983830030119d82653ba06006026073cc3003010018263a0700c043363184c1c181586d8260e0c00c368b6
  | 6, 1, 7 => 0x9838b618018cd8000e0c0102e1b50706008410b8098260e0c6400602607060060219a498260e0c00c04aa60004cc818018654270a0700c043363184c1c1801d998273807084060262983830030d80189413070602e0260983856b7010cd8267007061580264f84c1c18158098278f0706006026
  | 6, 1, 8 => 0x71a83003010cd8262e07300060263d06006020c80181c180a80c04006098d4302b010658260e3d06004116750383004018098e00e0c00c040060004c1c18818094260e0c64806026c884c1c180186d89613170600668607060080301159800131726c30035188383003011f581c640210406026
  | 6, 1, 9 => 0x3808022b045698130706056026070600803012118000e0c05c049253184c1c210b8098262e070604e0269484ca641018099fa130c14804196000600803010654262e580600668609ba43003011f58260e0c14804196098392c1801b858260e15808661960983830030164d8260e0c0ac045a6
  | 6, 1, 10 => 0x98383017011f580013071d804335000383047010014001307085940250983830210186d8260e118600602607061fe03010018260e1a80c0433609ba430030122d8260e0c32804676001281c2b010cd4260e0c00cd09a609838c8183780d8260e01809e23362586006020c801a70180200c04196
  | 6, 1, 11 => 0x726c30030100181c180200c0468600038b6042080d426180180b1219609e501c18018098260e01044668b60716e7a180200d8260eb386018026070631803010018260e1a860dc02607060060246001826700c00c041960700c0433002498260e5806004116070600817010cd8004a0700c051a5
  | 6, 1, 12 => 0x9838080301221896710c054060260004c1c3501959426350c200041960004c3003011f141c180200c05956250380803010cd81c18021bc06026172d41c180b80981c730c00c041960018c1c18110094a6310c00c041961d0383003010018961329904060260983830170122d8263a3886006026
  | 6, 1, 13 => 0x1703830030102994e130703004336318386a18019898273807030043365384c1c35019598260e0c134060262584c1c640c00d8300301064010f609dc81c180186d82603010ce341960983902180180982738070d4065660004c1c0c010cd496130700c040f609838300208c3d8262e0706056686
  | 6, 1, 14 => 0x2584ca603010cd8260e63860060260994c3017010658260e0c00f2e02600038b604018cd4260e0c1fc180260706008020886581c181580832006098380602198f98260e1a86158026318380602310cd81c7a0c01006026a484c3002088658279607060060260981006022b0658000e0c12004005
  | 6, 1, 15 => 0x72c03004018099fa0e0180866006098383003016718260e0c0842e026070d43003010018260eba060061b6188b81c18018098c61307060061b60716c30040186d8260e1a86006b76cd84c1c640c00d8260e0c00c059a6cc84c1c18018098260e0c6600602609ba41c030d8cd8260e0c10528026
  | 6, 2, 0 => 0x7060096b018098262e070d43011609838060219d3d8260e019583633609d9c30030d8658279e07060061b6098383002080cd8260e0c00f3a02607010060219a2d80013070d4de0350004c1c18011654260e01adc043364f84c1c1801809800130708804335098386a1801d3d826530710456026
  | 6, 2, 1 => 0x9838c818158098260e0180866196098b81c02088cd8000e0c030040050706008030143d8260e0c0ac05656098d43003010659900e0c00c056a609863400301065826180197c045e62503ace180180980013299903003509838c818208ad8260e0c00c059f60983830c0018098261801809e2196
  | 6, 2, 2 => 0x98c41c410180982653798600602609838300c0113d8260e0c03004566a484c1c18158098260e0c0ac049a6a604c1c18018098260e0c1b80419609838061b420cd827a10706006026098392c180d845800130186c661957e84c0602198658961307054041160c00c0419002498260e1a808ac116
  | 6, 2, 3 => 0x990c30210180994e4a0700c04336071cc3003015a98260e0180867a262c14c1c1801809895380700c04336259c46a18018098267a0200c041963184c1c350c04581c18018087c006098b81c18690098004a0700c043350004c3003010714260e11854060262504c1c1815809a92180200c04196
  | 6, 2, 4 => 0x994c3015018098940e2006006026000382e02198014260e1a8602e566318383003310658c61307008223361703830040e809800130c030041957e8b81c04018098260e0c00c05a360004c1c18018214000e4b01006025070101803010cd896530c00c04006098383002708458260e2d86006aa6
  | 6, 2, 5 => 0x706006560d801826310700c04336098382e022b0cd9fa13170600668609818301501809827a60706006026098398177018098260e0c5ac05a56098380803012318c61801808c419600038302b012494c61307084560260706006b7010018260ebb060061b6d204c1c1801809a044a0706006026
  | 6, 2, 6 => 0x27c1c04018094260e0c5e4061b6098e8316f018098941307030043360003830030127541c18020ac0433609838302b011f581c180200c047c6298186218018098c60e0210406026170386a180200d8260e0c03004686098b81c180113d8260e0c0880456609860064e0d8658260e0c009cc116
  | 6, 2, 7 => 0x7060061b420018261801adc0419609838302b0122d81c960c010061b60004c302201065400180186c32005258382a040180981c350200c045660004c2e02198655fa1801808320060994c30030123181c180180832006170380803010cd81c180180801a8617038300208801b4e130706006026
  | 6, 2, 8 => 0x9838300301601800ab0c00c041953184c1c180113d8261801808334f609b701c180113d82618019583619609838060219b318260e0c00c05ab60994c820301399826531d060060260716c3004019a1826534d860060262584c1c030d8cd81c180200c05aa60983830170d865827a90c00c04196
  | 6, 2, 9 => 0x98383022011a1b58130706006026318380803010cd81c180180a80926098382e02340cd8262e0c008221960004ca6410186d4940e0c00c045667e84ca6410180981c180200c04e16098b83003340cd8262e3d060060269184c1c18060098000e0200c045a53904c1c03010cd8c60e1a86008036
  | 6, 2, 10 => 0x994c302b010659fa1307190300360004c1c185a00942670070604e026098b81cb00c00d8000e1a9a806565071c43015018098260eb580c36336098397002198f9826180186d08196098383112018099ca13070d4300365383830030143d896130706018026098181c4101809826032f80866196
  | 6, 2, 11 => 0x4c1c03012e541c180200c04e66298c41c18138099ca1307060dc02609a141c18010459900eb386006026070602e022b0018260e06008668b609838c8180180980013170602e68509ce01c150180982603010cc32796098383047012499ca130700c043360012830030106543003010cc32006
  | 6, 2, 12 => 0x98b81c210180981d7602104060260004c1c52010cd49413070600602609839e6180186d8260e8c06006026250383017010cd8260e0c00c049a60986006680d865826a807060060265304c1c03010cd8260e0c084560263184c3002088658260e0c00f5c026076b43004018098262e01808668b6
  | 6, 2, 13 => 0x983b601801809b5e13070600602609839d018018098960e0c00c360069c03830040186d896130705c043360994c1c1837009826060700c043360983830030157d8940e0c00c0468609838301701221800060a81006025098186a1801809800180b80832005001281c185b0094260e7206004116
  | 6, 2, 14 => 0x383003012494c61307084060260986007b4010658e413070602e1b6099e830030d8658260e0c00c05b3609ec83003010658e40e0c00c0400609c1c0c18018098260e3206006336098c430030106581c180180998006098383017013ad8260e0c00c37b167298c1c1801989826180b808ac196
  | 6, 2, 15 => 0x7062d6030d801896a70705406026098383003db009896130c00c361967e8380803013ad81c180180ad4006298c41c180186d81c0401808ac1969c0383003012498260e208ac0456600038e603010cd430032f80832006098e83003011318260e0c6d4060261706008030106581c180b808d0006
  | 6, 3, 0 => 0x5398c1c350c00d8e0310706006026259281c18018098300301064f20060983830ff0186d826850c00c049a672838300301001826182080c047d60706006023119d8260e0f860820360004c1c640c05d41c180200c04336098383003011f58260e0c00f6e026919281c18018098260e0c0dc04eb6
  | 6, 3, 1 => 0x9de0318c018098a60e0c00c04c463186008030106594c0e0c00c040060983936180186d81c0420ddc06026098602e0234065826532080c04626098383003016e58260e0c00c0489609e381c180186d8260e0c00f700260983808032b06d8260e0c630061b6428383004018098260e0c00c368c6
  | 6, 3, 2 => 0x983856022b0cd8262e0706007aa609838300c014698262e070d40656625038060219a2d81ce40c0100602609862d6030d8658000e3201082035098386a18138098000e0200822335098600602b506594e630700c04336000385602198014263a07060061b6098386a18159598260e798602e026
  | 6, 3, 3 => 0x98382a0301595826350c00c325e6099e8301701065800131580866195099c01c180b8098004a07010060250980c04330ceed9d41307060a4026a483830030143db741307060060267e839e604018098260e01808ad1a6098383052011598c61307085940267284c3003010658262e0703004336
  | 6, 3, 4 => 0x98386a18401598260e06008fc33609efc1c18018098260e0c0089edb60004c3003342694260edf060060260004c1c65018094c6130703004336098183003010658a631070602e0262584c1c15af0098260e0c00c05bd609838302b0d865826530c00c041960004c3052010654260e0c00c05bc6
  | 6, 3, 5 => 0x4c1c6e010cd49613298604e0260003830040113d4260e15808d0336000383003011b54b01307060060269c03808690180981c350c00c040a6250381803010cd8260401808661960700c0433005018260e0c10406e060003808690180941c730c00c0456609838302101809827380719406026
  | 6, 3, 6 => 0x8104c1c03010cd8260e0c00c05c1609838300301701a5c53070600602609838306e0106da5213798600602607518300401809800130708404115001cc3003010654260e4d8602e02609de01c03010cd990130706006026098b81c1801b998262e070d4de036098383052011a18260e0c00c04e06
  | 6, 3, 7 => 0x98383076010cd81c730c00c046867e84c1c18013c19500e0c00c049260003806022b0294940e0c0ac04336e104c1c1801809800630700cc43350003808030122d4620e1a86006026098b81c1801809826b50700c043360706008022b0459fa1307060180260706056022b001800131706056685
  | 6, 3, 8 => 0x71cc30030165581c182380c049262983808030115981c5b0c010820360004c1c95010cd4260e0c09c04196098380602270cd80013070b0060252584c1c2b010cd8262e0c01006686000600802088654260e0c0ac0488625038300301249800181580832005250b81c03010cd8940e0c00c051a6
  | 6, 3, 9 => 0x4c5c18019394260e0c030043360706006b30100180013070609a0253904c1c181586d80013070bc06025098392c03013318000e0180866005098386a18019598260e1a80822336030380803011598260e0c0ac04eb609860061b708658261815808ac196030b83004018098961329860061b6
  | 6, 3, 10 => 0x4c1c640c0ad4000e10810060250012c1c18010416f00e0c00c040060983806022b0cd8262e07061940263184c1c5b1080d8260e0c00d6e1b6a604c1c2f018098c64a0700c04336070600802340458260e0c00c053060706056023400185c0e0c088040069c0380602198019fa130705c04336
  | 6, 3, 11 => 0x5384c0602198659fa130c00c3619609860560234065827380180866196070600602050658262e720600602609f0c1c18018098260e0c00c361960983806fc010cd8260e01809083360004c060219865400a10700c04335070d430040e8099fa0e1a810060267504c1c03010cd80013070d4ac115
  | 6, 3, 12 => 0x994c0c180180980013072d804335098386a183780d81c18018089c006098386a180113d8260e0c088043367e9281c1801809896131d06006026098381802198018260e3206008036098386a032b0018001307060047455304ca61801809827780c00c0419609839e618158098260e0198836336
  | 6, 3, 13 => 0x18c30033106541c350200c04336070d43002088018260e0c1b804686188383003010658260e3780c0433600038081d011594c61307060361160983a6c180186d826b50c00c041960983b8a210180981c180200c05c467518c1c18019898260e01808d0336098386b770195989613298602e026
  | 6, 3, 14 => 0xa604c5c18019a18260ee30600602609ce05c18019a1a521307060dc0260706006022b00181d670200c04566298c41c181580980013170600668509860061b198658260e0c05d6e026098396e02088cd93e130706004116099e8302b010658260e0180b2a336099c01c18158098260e0c0a4050f6
  | 6, 3, 15 => 0x38080c010cd4260e0c008b4116098d4300208865a46130700c0433609838f403010cd8000e1a810065659b84c1c18018099d40e0c00c04006250383003010cd827c70706006026000600803011f1426850c00c36196098c41c180186d8276d29904060260983830172b06d94e131706006686
  | 6, 4, 0 => 0x98383003013ad8261801808ac196098639003010658260e0c00f140263184c1c15018098260e0c05c368460004c30170d8656981307060041169c06006020c8018260e4d860560267e84c301701065896130700c04336070600602420018260e10bc8060260006006020c8014260e0104466196
  | 6, 4, 1 => 0x4c0c410180945c0e0c00c049260706006023400181c1802074041967e8380803010658260e1a861220260029c1c21018095d4130c00c041960983b9218018098260e5800c04336190600803010658004a070602e025070602e02198018260e0c00c36cc6001281c02088cd42670070d406566
  | 6, 4, 2 => 0x5384c1c640c00d826180b80866196098b81c183404594213070600602609838060219c3d827ca07060060260701006b7010cd8001307190300350004c5cb00c00d400130700c040f5000383028010014940e018086600607060de03010018c60e0c010061b6098386a2101809896710c00c04566
  | 6, 4, 3 => 0x608b81c18018098270a07030043362986006020050181c0401808661960706004110c80181c180200c045a67e84c1c2b010cd86a180200c041960983830290180989413018086619609860de030106594c1307060061b6071e83003010018260e0c0089e196098e81c35019598260e4d86100026
  | 6, 4, 4 => 0x72c03003010018267007060060260981830030106d81c35350600656609f301c03010cd8940e018087a3363183842030118989613070602e1b6098181c180186da980e0c0100602609838060219975a52130c00c041960004c0c03010cd4260ee5860061b61703830040b809800130708574025
  | 6, 4, 5 => 0x98383052010cd8260e1a83004336098b83003342698260ee680c043360003830033119d4262e070d406336098602e5f010658000e0200c04eb50001006022b0654a63107060060260700c043345801ae2130700c043360003808030122141c5b0c01006aa6076b4e6180180989413072d804336
  | 6, 4, 6 => 0x9838300208a6988a0e0c00c04cc6098381895010cd82603010cd16196098602e020c9e58260e32060041167284c1c180b809826b00c00c041962584ca6181580980c180a8100602609838060219a4985c0e0c010066860983830040600981c1801808010f60004c1c18238094260e3206082116
  | 6, 4, 7 => 0x986006020cf398261801808330f6098380602708cd81c0c018086600609de01cc0018098270a07060060260004c1c46010cd41c180180800b265398c1c180186d8260e0c0ad6e0260004c1c27010cd4260e1080c041962504c1c18010459ca1307061a4026098386a1801b85a92130706004116
  | 6, 4, 8 => 0x994c3003012118262e070b006026259c430030143d800130c0ac3619500038300208a495fa130c0ac041960706006020035d94c0e021040602600039e6040180940013071bc560250004c1c18240094260e0c00c05cf60983830270106d8262e070600410609838302b2b06d81c730c00c04336
  | 6, 4, 9 => 0x719030042080d82653071a406026070600802088cd94f4c0706006026098383002089f58004a07060560250706056021980180031071040602509d0c1c18018098260e021bc06026170386a18018018260ed680c04336098300602198658c6130725830036030380841018098260e0c0ac36846
  | 6, 4, 10 => 0x9838304137009ae2130c00c0419609ce01c030d8cd8260e0c008228b60986008030d86581c180186c01406071903004018098000e0180814335258382a030100181c3501808ac0060983818b7010cd9fa130700c04336170380602198018260e01968363363184c1c03198f98260e1a86006026
  | 6, 4, 11 => 0x70600602708018276dba06006026030380803010cd827d0070600602609860560219865826532080c047d6098384c030119d8260e8406006026098b86a18018658260e3d0100602625038300401809826060c00c0468607060080301269827070706006026250386a03010cd8001307060dc1b5
  | 6, 4, 12 => 0x706008690180982685070d430036001281c0c010cd41c350c088040060004c1c18013c160e060c010060260983830650180994e130706018026000c41c03010cd4260e0c09c0456609ce01c1806009826180180832926098b8060219865826180180a341960004c1c18060094260e0600866196
  | 6, 4, 13 => 0x9839c803010cd8260e5a00c043367284c1c210180981c180200c047d60983830210104582618e880c04196076b43003010018261801809c219609a141c03010cd8961307060561b62584ca61801809800130c09c041950994c3002088658620e0c00c041b617038300415809800720706006f15
  | 6, 4, 14 => 0x9e1c7418018099ca130706056026070600602001b58940e01adc0433609eb43003010658265307084060260706006022b02980013073e430035318383003310cd896130731c0602609860565f010658260e0c09c046860706008030122da700e0c00c36006098380602e90cd8260e0c00d6e026
  | 6, 4, 15 => 0x9ce030030d8658260e0180866d160983830030da118001801808141950983831d401809800130c00c361957e84c30030106585c180180832006e984c3003010658260e0c254043369484c1c18138098000e0c11c0492500038081d010cd426530c00c050f609838302c01809826181580832796
  | 6, 5, 0 => 0x72ad41c180180981c6a4d860060264283830030100181c1802030060260983830170113980013070089e335539281c1801809895380706006026298600803010658004a070600602509838302f0180981c1801808660060759c0803010cd8940e01808661965384c30030d8658c60e7206006626
  | 6, 5, 1 => 0x3184ca6410180982653170d43003609a1430030106581c03010cc00eb6098380456088cd826180180866196098b81c640c00d8260e1adbc065660706044020c80181ce40c00c04006508383003010cd8000e0104466005098386a182b04581c1810810060260983830f7011a181c1801808d00a6
  | 6, 5, 2 => 0x4c1c26018095fa0e0200c04566098383017012118260e0c00c37d563184c1c1801d958260e0c06c221962584ca6150180985c0e0c010060260983830b6010cd800130104466195070d43003012498260e3d060061b67504c1c180b809894130706018026188383003011a182653070d406566
  | 6, 5, 3 => 0x983830022b13d826e90700c048b609838061b19a2d800180207404195098384203010f18260e011a022336003f40803010654000e0c0089e0050980c04330c8018260eeb06006026753f41c04018098260eb388406026948c41c180180981c1802074045660003808032b06d41c042080c04566
  | 6, 5, 4 => 0x4c300227865400131d0d4065657e8380803011a18260e0c00c370f60701006022b0cd81c1801158220060986006020c9e59ca1307060060260004c5c18340454260e0a80c04196b386008030106581c180203004336070d430040b809894130705c043360983bae18018098260e0c1bc2e026
  | 6, 5, 5 => 0x380817011594260e0180867c460018c1c21019894000e0c088049250706008030d86594e0e0c08406026098b83003340018260e0c00910116000100602198654001801044320050004cf403011e5426180186c329a6073e43004018098940e0c008223360706206020050181c180207404686
  | 6, 5, 6 => 0x7060046808801bb0130700c04336298183004018098260e580602e0260983ace0c010cd8cc0e01808668b6070d43003011b58260e0c00c040f6098b83184019a18262e071bc560260983830023413d8260e0c00822eb609ba4060219a2d8001303060061b509818304101809800c80706006025
  | 6, 5, 7 => 0x9ce07418018099d413070840602609860046808865826180180833db62584c1c150186d827da07060060260983830170143d8260e0c08574026000b83004019a14260e1a8600410609838302b01139800130706052025098380602ec8cd8000e1080c040050706006020ca4981c0401808d0336
  | 6, 5, 8 => 0x70600984018098a631070600411609838079d010cd8260e1080c04686298383004138098267007060041167504c1c181580981c350180866006070600803013ad81c180180b88006098b81c180600980013070604e1b50983830411380981c180205c0419607060080301221826701706006686
  | 6, 5, 9 => 0x983818022b0cdbb0130c00c04196a604c1c03010cd8262e07060440260983bba18018098262e0705c0433625038300c018098260e0c118043360004c1c03010cd4000e0600866005ee04c1c180113d8260e0c030047e62503ace03010cd8260ed6860061b6098b81c350c05d8260e0c47404686
  | 6, 5, 10 => 0x811281c03010cd8e00e0c010060264f84c1c188e00981d670c00c049d6000c41c180186d4620e0c10406026098b830030d8658260e0c00820196098383017013858001306008661958104c1c180180981c350c010560262504c1c2b010cd8260e0c1bc56026098381802278cd8300401808d0196
  | 6, 5, 11 => 0x9839c8180186d85c0e0c05c04006f084c1c18018099fa130700822336098396018158098260e0c00c05e060983831df018098260e0c0dc06026098381802340cd8260e580623a026070600602050cd8262e0700cd0336250b81c18018098262e1a86006686098383003017798000e1100866005
  | 6, 5, 12 => 0x983807ae010cd81c6c0c00c046867e84c1c180113d8260e2dcf4300360994c5c1813809800130c20804195170383003340018260e0c0300400609838c841018cd80013072d004335b6cb81c18018099fa13070606e0269184c1c0c010cd9d413070600602625038300c010cda980e0c00c04006
  | 6, 5, 13 => 0x9184c1c18018098260e0c158361168383830040180981d673980c043360759c30030124981c180207404336250380602340cd9fa0e0200c04336001281cb6010cd7c6130706006026f104c1c1801809894130700c0433609838306f018098260e0c5840602609838060219a6982685070602e026
  | 6, 5, 14 => 0x72c0d8180180981c182380800926001281c180104541c180104466006919281c03010cd8c21307060060260983807b6010cd800130c06c22195070604402340018260e0c0089e3362a8b81c18018098262e07060a402600038060219a495ca13070b006026000383004060094262e070ac04336
  | 6, 5, 15 => 0x17038302b010018260e1a9a80656600038086f0180941c180200cac1b6bc3041c18018098260e06008671a6000380817010cd4001307084061b525038300301001800137480c048b517038e6180180981c180180934006098382a03011598940e0c00c04eb609860061b0c8018260e5806006026
  | 6, 6, 0 => 0x98b81c03010cd9fa1307030043360983831e5018099ca130706004116098383003017919ca1317060066862504c1c185b0098260e0c00c04d7609f301c18018099ac1307060060260983830030df1182670071bc0602609838300301175800180200c3619517038300401045826530180866196
  | 6, 6, 1 => 0x98383052013ad81c180600c040060004c1c18230094940e01808669260759c0602198018940e01808671a60004c1cc0018094260e0c0312a02607060060234249800130700820335
  | 7, 0, 0 => 0x5384c1c182080c04e0009ce01c180186d82738070608203013bf427380706006027000001c180180814a000004c1c180186d40013070608203013001fa130706006026000b81c180180800c00e984c1c18018098260e1a86006020cb800260ed6860060260004c1c1801809ccc1329838317701809cc6130706006020db84ca60e0c00c04007
  | 7, 0, 1 => 0x18c26180180832c13170383003011a1c00134283830030133a8c61307060060275384c1c180180866e139c0383003010cdc001307060060219b18c260e0c00c04567099c0a60e0c00c04e00000c41c180180940063070600602003000262e0c00c04196000181c180200c04c00298383004018098262e0706006022b38014e1307060061b6
  | 7, 0, 2 => 0x983831770180836e000759c3004018098277807062ee0301392c262e07060060270004c1d770180866c130706006020d801c000007060081d012800000e021040602500001fa0e0200c04a63098383003011a1c00130700c043300304c1c350c00c04cc70004c1c180106c22c0009839c818018098000009838041119a84c5c0e0c1bc06027
  | 7, 0, 3 => 0x2504c1c180180866e0009838b618018098000e0c5dc060200304c1c1801808ac0070004ca62e0c00c04c000004c300208865400130c5e406020cb0001c180200c041b60004c1c180115822c00000380803010cd4000007060041100292cc61307060060270994c1c350c00c04e1307190304101809c000009838300227a800260e0c00c04796
  | 7, 0, 4 => 0x4c1c1801808bcc00098383003017118004b09838300208b04c1c1801808668b70000030040180832a1329838300301065c260e0c610060234384c1d671a8600602709838317701808d0e00070600803011598260e0c00c0468003800001307084060250994c1c710c00c04e000983830030119d8001307060046808b00026180180832006
  | 7, 0, 5 => 0xe998c260e0c00c04e0025838300401809800130700c04331f304ca63107060060277e84c5c0e0c00c04e00098392c18018098260e0c030060219b800260e0c00c0540600000260e0600866a000004c1c35019594961307062ee030138001c180200c0468600760260e0c00c04c130706006020dbc5c0013070d4060219b04e700e0c00c05c47
  | 7, 0, 6 => 0x4c1c1801808b4c00098d43003010659d413070d4300301384c1c710c00c041b72584c1c180a80c04e13070d4300301159c260eb386006020cb84c5c0e0c00c043370004c1c035b80866c004f84c1c18018098276d9c03830030138001c350c00c040060004c1c710180866c003184c1c180186d8c613070608203013bf4c6130706006027
  | 7, 0, 7 => 0x383003010029ec00098b81c18019a18260e3886006022b384c1d760c10406027000001c181100800a1317038300301189c006309838301701318c260e7206006027000000c180200c04a13070d43003011a1c000025038060219a84c1c18018083619700530260e0c00c04c63098383003010cdc0013170383017013000260e0180866196
  | 7, 0, 8 => 0x4c1c640c00c04c0009838c8182080d8001307060041119b000260e0c5dc061b6098383041bb80c04fd309838317701809c0013b40383003013000265307104060267e84c1c1801809d6e130759c3003015a9c260e0c00c04560cb92c260e1a86006027003f4260e0c00822c000706006020c801800133886006020cb00096a70706006026
  | 7, 0, 9 => 0x3830040180866c00098383003011f58000009838b61801a800000e0c00c049250018c260e1080c04c139c038306901809c001317038302b01318c260e0c00c046770004c1c183480c04c000759ce61801809800fd07060080301300094130706006026098383003010cc00efd09839e61801809c0149098383003013000260e0c00c049a6
  | 7, 0, 10 => 0x7292c260e0c00c04e000004c1c180104140013170383003013000277207060060267e84c1c350c00c04e00098383021018098001307060061b78b000260e0c030060260983b5a350c00c04e000994c300301065800130759c060219b04ca60e0c00c04567000001c180205c04a003184c1c18158098001307060060245b04c5c0e0c01006027
  | 7, 0, 11 => 0x2603010cc32a000983806022b0cd80013b386006020cb000260e0c030043360004c1c710c00c36c00098386a180b809800000700c0433002800260e1a860065660004c1d740c00c04c003184c1c18018098260eb386006022b392c265307060060270003ace180180800c13070d43003010cdd4e1317038300301384e702e0706006027
  | 7, 0, 12 => 0x1281c180180866c000706006022b001896130759c300301380000131706006685098383003010cc32e000983aec1801809800130700c046819b04c1c1801adc043370983ace180180b2ae00000383004158094260e0c00c041b42384c1c710c00c043370018c260e0c32804c130759c3003011a1c001307060061b0cb3f4260e0c00c04197
  | 7, 0, 13 => 0x994c1c1801809cce130706006020c9e5c000009838c81801a800260e0c61006026000383003011a000c003904c1c180186d8001329838302701312c260e0c00c041b70004c1c1801809d6c000986006022b0658004b09838060219b000260e0c05c041960004c1c180180910c000006006020c8014001307062f20301304c5c0e0c00c049a7
  | 7, 0, 14 => 0x983b5b670c00c04e13072c03003011a1c00130701006022b3000260e0c630060260004c1c03010ce34c00298c41c1801809800133d06006020cb00026700706006026098386a180200c04e009c038300401809800fd098383052013000000e0c010060255304c1c182080c04e00098386a181580980013073cc3003013000261801808d0196
  | 7, 0, 15 => 0x4c1c1801adc04c000004c1c181100940000098382e0219a801fa0e0c00c040060012c26530c00c04c00318383003011898000009838300c01284c1d670c00c043375384c1c350c00c04e1307060080301065c00fd09838060219b0001c1801808009260004c1c350c00c04c1329838300301189dfa130759c3003013800260e0c0ac04196
  | 7, 1, 0 => 0x1c180b80800afd098383003011a1c260e0c00c045619b84c5c0e0c00c0400700000940e0c00c04a000706006021980194e130706006020cb800260e0c00c368460000026180186c32a007e84c300301065800130706006020cb000262e0706004116753f4260e0c00c04e000983830032b06d8260e0c10406022b3bf4260e0c00c04567
  | 7, 1, 1 => 0x4c1c040180866c1329ce01c1801809fb0130759c30030138000013070ac043350004c300301064f2c007284c1c180180980013070600602b5300026180197c041960004c1c180b808d0c13380b81c1801809c260e0c00c046819b80000130c05c04195000b81c180200c04c6309838317701809c0013070602e022b300026180180866196
  | 7, 1, 2 => 0x98b81c180180832e13070600803011a1c27380706006020db800277807060060260029c260e0180866c0009838302b011a1800130c01006020cb00000130700c0433509838300401808ace000004c302b010654260e0c00c04338d3800260e0c0ac04566000001c180200822a0000038302b010014262e070d43003013800000e3986006025
  | 7, 1, 3 => 0x4c1cb00c00c04ce5098b81c1801809c004a09838060219b29c260e0c00c04687a604c1c1801808d0e0009838306f0180980013070600602343000260e0c05c04336003a8260e0c00c04c007e84c1c180b80980000070600602002800260e1a860041160004c1c18018089ccfd098383003010cdc260e0c5df180301380000630706006625
  | 7, 1, 4 => 0x262e5a838300301384c1c180200c0433709de05c0e0c00c04e00098383003012498001317038060219b000260e0c0ac04336ec3f4260e0c00c04e131703ace1801809c001307030060219b001fa130706056026
  | 8, 0, 0 => 0x383004018094260e0c00c040060004c1c18010454c6130706006026098b81c180180994e13070600602609ce01c1801809800130706006025098383004018098001307060560250983830030118980013070602e025098383003010cd8001307060061b5098383041018099fa130706006026
  | 8, 0, 1 => 0x98383003011a18000e0c00c040050004c1c03010cd4260eb386006026098383003010658260e1a86006026
  | 9, 0, 0 => 0x130706006025
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff8cfc493fe33f124cb77c3f6f2c13010030f0338e2da32f124378c3ff900000feff
  | 0, 1 => 0x34fb3fbfff223f024cb04c0400d3ecfe3f7c887c090d3ecfeffc873c006cda30f124
  | 0, 2 => 0x30f000002d7eefeffcb04c0400c3c0ce38ffffc040209de011bcf0fcc71f3c3f0100
  | 0, 3 => 0xc973c3b6f2c13f1240000000020dde0fdb497343b6f2c13f13f037703f6f2c130fc0
  | 0, 4 => 0x3080338832c130fdbb68c83f6f2ddf0fdbff8cfc490c3c0feffcb04c040000000000
  | 0, 5 => 0xcb04c0403fa33f12434883c0932c130100000003803f2230edb30f033becc3c0fe3c
  | 0, 6 => 0x30f03f8fd28110100ff8cfff90c3ccce3b34fb3c0ff2ddf0fdbff8cc0400c3c0f024
  | 0, 7 => 0x378c3c490d220f024b68cbc490d3ecfeff34f83c093fa33f12434883c09209de0fdb
  | 0, 8 => 0x30f033be0d3ecf03fffffc046cd220f024ff8cfc493fe33f124c800c0003f223f024
  | 0, 9 => 0xcb04c07012ddd0fdb30f3338ec05cc0edbfffffc493fffff13f30f03c09000000ec0
  | 0, 10 => 0x30f03008208120100ff8cc0400c3cccefbff8cfff90c3c00e00cb04c0403fa33f124
  | 0, 11 => 0xb7ffbfffc0810010034883c090c200c020ff8cfc491f7edfeffcf0ccc713ffff011b
  | 0, 12 => 0x3b6ffffff124cb04c3c03fa33f124fffffc492da320100fffffc493fa330100
  | 0, 13 => 0xca04c0400c3c0c02000003fb93fe33010000003fb93fe330100c800c3802d222f024
  | 0, 14 => 0x3800d3ecce3830f003b6f3c3f3104fbf4c0403ffff0fdbfc88c0003fe33ffe4
  | 0, 15 => 0xb6ffbfcfcd220f02400730006c01cc0edb30f0300e32ddf0fdb030403f000000fee4
  | 1, 0 => 0x7d887fb90c3c0ce20fdfbffbfd20010000cb07c070cc3c00e18cb04c3f00c200ce20
  | 1, 1 => 0xcf0fcc710d220f02430f033be0dffcffff34883c0920c120fc035fb3fbfe00020000
  | 1, 2 => 0xfffffc4932ddf0fdb34fb00000c3c0000000700386000000ec030f033880c200fee4
  | 1, 3 => 0xffffc04000000f024000033be33c3f3107fc88fc09005cc0edbfe8cfc4900000fee4
  | 1, 4 => 0xfffff3ce3ffff010030f000060d3ecf0ffffffc04032c130fdbfffffc4933c3331c4
  | 1, 5 => 0xffffffffcd3ecfeffb68cbc490c200ce20cb77c040001cc0edbcb77c0403f223fee4
  | 1, 6 => 0xb6ffbc4fcc3c0c038fe8cc0400d3e0fe3cb68cbff900000000030f03f8f3fe33ffe4
  | 1, 7 => 0xfffcc0403fe33f124000000000c200c020000003b6c0000000034fb3c090d3e0fe3c
  | 1, 8 => 0xcb04c3f6c00000e1830f03008001ccfeff00003fbfcd220fefffefcc040328130f00
  | 1, 9 => 0x3b6f3c3f310430803fb9001cc001b30f333becc3c0c02003773ffffffff3107
  | 1, 10 => 0x3c093ffff0fdb3080000032c13010034883fbfcc3c0c02034f83c0f3fffff13c
  | 1, 11 => 0xffffc040ede32f124fffffc493fe33f1e4c800c0003ffff011bfffffc4f0d3ecf024
  | 1, 12 => 0x30f30006eda32f124fffffc493f223f024cf0fc070c00000ec0490043b0005cc0edb
  | 1, 13 => 0x730386fffff011b30f3338eeda32f12400003c0ffffffffe4fcfbfc0ff2c13ffe4
  | 1, 14 => 0x30f030080d220fee434fb3c090c3c0f024fc88c0003200300004973400033c3f01c0
  | 1, 15 => 0x820483c000000fefcffffc3f02dbfef12430f033becd3ecf03fcb77c3f6cd3e0fe3c
  | 2, 0 => 0xff8cfc4932c1f01c3cf0fcc41001c00e1830f03f8f3fffff13fca04c0400c3c0fefc
  | 2, 1 => 0x3b6c00000e0030f0300e3fa33010030f03fbf3f3effe3f34883c0932ddf0fdb
  | 2, 2 => 0x34fb3f8f0c3ccce3b34fb3c0fff223000034883f89324030ec0cb04c0400c3c00ec0
  | 2, 3 => 0x34fb3c090c3c0ce3b308033880c3c00000007000000d3ec000000003f8ff2c1f0fc3
  | 2, 4 => 0xcb04c3f6cd3ecfeff34fb3fbfcd7ecf0ffffffffcfcc3c0000034f8000033c3f01c3
  | 2, 5 => 0xcb77c046ffff30100fc88fc090c3c0fefffffffc4fffffff124fffffff90c3c00e00
  | 2, 6 => 0xffffc040320030000ca04c04020812010080008000000000e0034f83c090dffcf1ff
  | 2, 7 => 0x3fbf30100fc88fc09001cc0edb34fb3c0f32c130fc334fb3f8f3f3e3fe3c
  | 2, 8 => 0xfe8cfc493fe33f12434fb3fbff2c130f00fe8cc04033c3f310730f0038600000f024
  | 2, 9 => 0x3c0933c3331c4ffffc3f6ffffff124b488800033c3f0100ffffc3f6cd3e0ce38
  | 2, 10 => 0xcf0ccc710c3c0fe3c308000003fa33ff2434fb3c09000000edb30f033bef2c1f0fc3
  | 2, 11 => 0x730006c00000000ffffc070cd3e0f03c30f33f8ff2c130f0030f03c0fc0000fe3c
  | 2, 12 => 0xfbf4f3fe2da320100b68cbc49009d00f1834f83f8f0c3c0cefb8000838033c3f3104
  | 2, 13 => 0xb2f4b3ce1e201c020fffcffff121c10e1879f373bec102c300779f073be3fa33f124
  | 2, 14 => 0xb6fcbfcf3e3c3ce3878f0738e3e203c020020400403fe330fc0ffffffcf3ffffc120
  | 2, 15 => 0xb7ff80403ffff0100490040303f223fefffe8cfc4900c10010033f733feffbf3ff3c
  | 3, 0 => 0xfefcffcf3f3ef0000fc88ff892d3e2fe3c070f0c71fffff0100b68cbc49125c10ed8
  | 3, 1 => 0xfc88fc093fa33f124cb04fff92d222f024000003b000c100fc0820480403ffffff3c
  | 3, 2 => 0xb78fbc79ffa33ff24b284b0483f22ff02700733c0fedbf20f00ffffc3f02c3c2ce38
  | 3, 3 => 0x3b6ff623fee4b68cbc49004000ec0fffffc4900ddc0fc0ffffc3c032c130fc0
  | 3, 4 => 0xffffc3f03fa33f12449034030ffffff124017303b6cd2200000fcf8f38e0cfd0cff8
  | 3, 5 => 0xfffffc492d3eef03ffffcffff3fffffffc00000c01ed222f024cb04c3f000000f024
  | 3, 6 => 0xb6ffbc4fedbfef13fb6fcbfcf2dffef124030403f032ddf0fc0497343b03efd3c120
  | 3, 7 => 0xfe8cc0403ea13c12000000006c000c0003037700403ffffcf384b074070ede32ffe4
  | 3, 8 => 0xff8cfff93fff3fffcfbf4f3ce00c1c01c3fc88fc0ffffffff3c000003b6d2c110fc0
  | 3, 9 => 0x30c0ddc0100ff8cc3f03fbfff13ffc88c0003fff3fffcfbf4f3ce0cbd0cf38
  | 3, 10 => 0xfaf4f3ce3fe33ffe4490043b02dbf2ff3cffffffcf2d222f024cb04c3f03f3e3f024
  | 3, 11 => 0xca04c040125cd0000ff8cfc493ffff01c0020400403fe33ffe4b48880003ffffcff8
  | 3, 12 => 0x31f333bec040c00c3fffffff93ffff01c3fffffff9001cc001b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff625724bfd8bfc92ff62ff24b8c800800f3f0338e28a76a36d1f6216d480003f7ff
  | 0, 1 => 0x1cdf14dfff10bf492e32023003fffcde3f5c4255248737ff7ffe09de92b40a74036d
  | 0, 2 => 0xf3f0020028482a800e320eb203cfc3eeb8ffff02002f90af3520c0fcc71c303c0000
  | 0, 3 => 0xfd62ff24b8c80082de320020028ef6ab6d5d625724b8c80583f03bd02db78c83afc0
  | 0, 4 => 0xf360338438c83ffd2a29d5524b8ef6ab6de3bdebfb7cfc3ffffe320aad038c82ab40
  | 0, 5 => 0xe320aa003fb7ff7ff0000000038c83afc0e32023803f108036df3f033df7cfc2ef7d
  | 0, 6 => 0xf3f0378fd7b7d57ffe3bdebfb7ffc8de3a1cdf140ff8ef40b6dff6202003cfc2ab6d
  | 0, 7 => 0x3bd02db40274002da29d000b4737d54bff3fd020b7f90bf7d2009d00db68a76a36d
  | 0, 8 => 0xf3f0fbfe3fffc583fffff1604b8ef4082dff62fff4bfd885812e000e9203f1085012
  | 0, 9 => 0xc87017ffd5ffff3fd338f406f4082dffffff24bfffc583ff3f0fffff8c83afc0
  | 0, 10 => 0xf3f0020a28802a340ffff02003cff4cf7dff62fff4bcfc08e000000885038a76a36d
  | 0, 11 => 0xa3bdaadb40a74036d1cdf140ff8ec08e28e3bdaadb577fd5cbf0c02cc70bfffc082d
  | 0, 12 => 0x5524bfffc5812e320eba038a77a7edffffaadb68a740000fffffff4bf9080000
  | 0, 13 => 0xe200e9f03cfc0cc100000e9fb78c8008000000fdfff8ef40800e320eba028002a000
  | 0, 14 => 0xe320eba03fffcce38f3f057248303f3082f3f002003fffd5c92fc4200003ffffffff
  | 0, 15 => 0xffffbfdfe8a74822d009d000b40274036df3f0330e38ef7afed032002d000003f7d2
  | 1, 0 => 0x41bd432b7cfc0ce10fd62ff249710954920c02cc70bcfc00a28ff62fff4b8ec08e28
  | 1, 1 => 0xc0fc871471095492f3f033de07ffc5b7f1c421404a8c82ab401dff160fe8002a000
  | 1, 2 => 0xffff228b7fd8bffd2ffff02003cfc08c00e3b0238a00003a7c0f3f0238a38ec3afed
  | 1, 3 => 0xffffaad00000050120000f9fe0303c1007e000e920004800800e200e9f000003a7c0
  | 1, 4 => 0xffff338e3ffffac80f3f0020a0737c517fffffaa0038c83afc0ffff020b4003721c5
  | 1, 5 => 0xffff16dfffffcdf7fa200a8003cfc0ce38e3bd0200071095492ff6202003f10bf7d2
  | 1, 6 => 0xbedfbcdffcfc04838fedf00003ffc8de3aa29de9fb40002a340f3f0fffff8c83afc0
  | 1, 7 => 0xf3fd020038ef4082de32022003cd80ce100000fdf4b8c808a001cdf1404bcff4ce3d
  | 1, 8 => 0xe320ebfb78c808e28f3f0338400277f7ff0000552fc710bf7ffffff020038c83afc0
  | 1, 9 => 0xe9fb4303e2145f360fff4871085012fff277aebcfc08a2803bd16dfffffc1807
  | 1, 10 => 0xfdffffffc0800f360020038c82ac00009dfdfffcfc0ce381cd2140ebfffc583a
  | 1, 11 => 0xffff020168ef6ab6dffff02003f10bf5d20000c8203fffc583fffff120f4737c002d
  | 1, 12 => 0xfff21604a8802a340ffffffffff10aa0000c0f005178c808f4041204320075885812
  | 1, 13 => 0xff623784bfffc0800f3f0338e28a77a7ed0000140ffffffafedfcdffd2ff8c83ffd2
  | 1, 14 => 0xf3f022000710bf7d21cdf00003cfc3fc92fc42e92038002a0005d6202000303f21c0
  | 1, 15 => 0xe320abd000003f7faffffebf02fb7ea36df3f077aebfffcda3fff625724bfffcde3f
  | 2, 0 => 0xffffffffc003721c50c0f88003cd80ce10f3f0ffaebfffefb7fe200a8d03cfc3fffa
  | 2, 1 => 0xdb78c82af40f3f0328e38a740000f3f0fbff7fffffebffc423504b8c83afc0
  | 2, 2 => 0xffff378ebfffcde3fffff370fff10aa000e3bd238b78483ac80e3bd02003cfc3afc0
  | 2, 3 => 0xffff228b7cfc0ce3de32023803cfc08a00e3b002000737c0000e320378ff8cb7afc5
  | 2, 4 => 0xe320ffffc737c503fffff77afc737c503fffff378ffcfc04c10fff202000303d1082
  | 2, 5 => 0xff621604bffc80800fc42fdf4bcfc1debf1cdf140fffffc583ffffffff4bcfc00a00
  | 2, 6 => 0xffffebf03f10bf492e320020028802a000e000a9003cd80ce10fff216048737c517f
  | 2, 7 => 0xe32023803ffc80800e000a8000710850121cdf100f78c83afc5ffff338f7ffcbfeba
  | 2, 8 => 0xfc42fd74b8c82a8001cdf55fff8c83afc0fedfe9f03bcbc1807f3f0130400003f492
  | 2, 9 => 0xa8db4000321c0ffffebfb7fffea800a000a8000303f2080ffff02db7ffc8ce38
  | 2, 10 => 0xc0fcc71fcfc2ee38e3b0020038ef7afed1cdf140ff8c808f6df3f077fff8c83afc0
  | 2, 11 => 0x1cdf140ff8c808c00ffff02000737c503ffff2378ff8c82ae00f3f0160fc0003f7ff
  | 2, 12 => 0xf3f0fbfe28a76a340a29da80000ef40b6df3f0338e3cfc0ce38e320ab800303f31c7
  | 2, 13 => 0xf3f0bbde3f109d492fff2fffe975895c92fff277ae8303c1007f3f073ae3fb7ff492
  | 2, 14 => 0xf3fdbbdf7cfc3eeb8fff277aebc103e490020000d03fd8bafc0ffffffaebffffec90
  | 2, 15 => 0xa3bd02003fffc0b6d000040203f10bf492f2ddf9ff40c800800f3fd33df7ffffffff
  | 3, 0 => 0xfff2fffebf37c0000e3b0ebaa3cfc2ee380c0f0451ffffd5c92a29dfdffd45814c90
  | 3, 1 => 0xfc42fdffffb7ea36de320ebfb7c102e410000000d038c808f40a20000003fffeee38
  | 3, 2 => 0xa29da8db7fd8bffd2a290a8da3f13ff497009d140ffcff6af40ffff43203cfc2ee38
  | 3, 3 => 0x55ffff58bfc92bedfbcdfc04800800ffffebfb40ef40b40ffffabd038c810c80
  | 3, 4 => 0xffff02d03fb7ff7d20c024420bfffeaa2801205724802740000fff2fbae3cfc0cf78
  | 3, 5 => 0xffffeb202f37ef03ff3fdfbff7fffffffa00000401e8a42a228e3bdebfb40002a000
  | 3, 6 => 0xa29da8db6fb7c503ff3f0bbde28ef6ab6d03bd02db78ef7afc05d6243203cfc3ec90
  | 3, 7 => 0xfe42a8d03cb43e7f80000000b43008100203bd02003fffeef780c0f4471e8ef6ab6d
  | 3, 8 => 0xff62ebf03cfc3eff8f3f0bbde000340145fc42fd2ffffffffff0000000010c810fc0
  | 3, 9 => 0x5140ef40b6de3bdebf03fb7ff7fffc425524bfffffffff3f0fbae3cff4cf7d
  | 3, 10 => 0xf3f0fbfe3cd83efd05d625724bcff6ee38ffffbbdf68276a02de32002d03ffcaaa28
  | 3, 11 => 0xe200e920175895c92e3bdeb203ffff29c0029d00003ffffffd2a00000003ffffeff8
  | 3, 12 => 0xf3f0338e000000000ffffffffffffc0945ffffebf0000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 486 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 486 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 486 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 486 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 31
  | 5 => 1022
  | 6 => 1500
  | 7 => 265
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf2c614bbf12d62a8edbd9950e3bdd939c73e7937b20a03c8aab0617e9094d9498be9deeb8b51deea7a4a74767313fb696a79da2363f71f876281b16f5ee103d8537b31c35323cb9e503827224ae4565145289bb1442a408e37c69bde28b02ec725fc3de0208984ec17ad1ad50f9ced900c4ca62608c4963e00c0b7ff
  | 5, 0 => 0xa53b1a80a3f251c0a0561d80a04ee5b099f7e66098a5b310956dfc10941f5fd093df5b508eed56308c609e2087da85b087d822708776c2c086ca2cb085a11a6081a83830813ed8607f4da1e07eb7a9107d58f44076cd7c8075c8d3006cfb0b90670317a06441ea3063857f70631bf700631958a05b9a97b05a96de705a48910058fe465054b421f053458ac04e97fe6048f4c1d047dcff4047af66c045edd9f0422de320404ba2303b42032039723580352af97031079e7030c2a0a02fe436a02ec591102c265e302bde49f0243d8e00215b6b90202742d01c6d0ef01aa0a15017c9f03017012be0121c8a40104e62600b6507a008b302d003be68d000a9f7f
  | 5, 1 => 0x1459abc413df72fa139cda9e139174c4137fdc2e135e012d134a4ab0134387da130505cc12e0b85212da0b7f12bacd5a129b26b51287f9a912808540124b9e67124b4ae812136b8911fb318c11c93aec11c10441119f2c2d1162828a11459d50111bbcc51114168311117d9810c8231c10ab93c810745f97107310a9106c25601069130c1016d69b100a3ade0fded4070fc6b1370fc6a5da0f6c851b0f49110e0ee011f10eb7f6fb0e91075c0df93ef90d86d6370d5325160d2983220d275e4e0cfd36fe0cf7a48f0cf664ad0cf157e90cdb96380cb54eb00cad96230c4fb3330c493f0c0c16e1300bb224900b3ef3370b151dae0aba712b0ab94ae50a5f30f4
  | 5, 2 => 0x1efad9d91e8e73001e8492181e6897a71e3f81531de106f91cfda4c61cf1e73c1cc1a5591c94475b1c8009fc1c50fc141bf65e611bf31c1d1bf0cd701be7bc6f1b9d63541b8af34b1b34be5d1b3427011b1409761af614c31ac07e9c1ab47de01ab10f5f1aaf3f061a91bfb61a7a74411a5642c21a36544c1a3360e81a26502b19fcdcbd19e7544c199c864319911d93195517a1194b22c11931dd8918a906a317ed45a317c851ae17b929651783ae67177f280d177bf1dd175ce43b1759dd5d1748d85c16f1434816e2bb7f16d353c216be7cbe16a858d216a2a7de1680bf8915f2bee61564c0181556aaa915420d4814ccccbb14be8ca8148f09521486c329
  | 5, 3 => 0x28f683af28bc154928b59dc2287d9b2e287b8a4d2865826f2837be2a27f6e58a27a68432277442da2716655026f4575726c31a6e26bf2f71264f1f1a2648c241263595982634fc9c261e25322610bfad25e04e0025cbbd1225bcf4cd25a9217f258dd102257edd6f25579dfe2541a7db254092b925315c6924f1639c246b0ba324537dff243386d52428ee8c23ba159f23b5633f238b1bef230353b722ccf5ce2286f68522830414223b806f21f6eb2a21ebea0b21b64110218e05ac21871f71217bfb182154ba42213eb13d211c6f822101949620b68a53204f978d2034387b202e102c2006ae9f1fe72d781fd80bfa1f4edce61f42cc9f1f25df601f15fa29
  | 5, 4 => 0x33be403933aa67ff336e2a7133533b0c333b254932d034be32c517523282cf1f324242d1320f8cd931ed0ea2319f5b8631841c223182bd7a317acda0317a3f02314e9e3f30f7a67730cb4c3130b77c22308214713076aa283057f08c302abfb5301340cb300c9c112feb7fd12fd3cae82f9f757d2f4799882f411c702f3799a92f2604472f2513772f09e51e2ec00ae82e7043922e365ae32e1f74712df0cdaf2d564e972d0e5ef32d09f64a2cd391762c97487d2c7010662c4abe6f2bf6e8582be855512be1a9422bd85e3c2ba66a0d2b8c7d1e2b78d2a62af2086e2a71370c2a34a13129d5dae929c66e5529a459d5298b6d7329368a3b2922d55628f8a8c8
  | 5, 5 => 0x3f162f393ed3df463e87fe9e3e83c4ce3e7086603e4f7f033e4280aa3dd20ba83dc40af13d63db5e3d1521553d134c963d113fc73cda53d83cc5e7403cb993013c9219a23c2e994f3c2e12be3c2e0ab13c1944af3bfc90f73bf7ecc13bda71083ba5cadc3b576e793b1f6be53ab750033a5b7fbe3a479dec3a2e43a639fc27c839ef97523987a3b43970223b38c6ee7d38c18f4438510f30383e154e383429d2381f662837fb80b5376910c0375932bd372a9f9537209b5137157b98365bb0a13612577a359ef691358aa024357116a2356578fc355bd4183558dba3354d569d352b0958350a50a0348c4dd4345fd7e534544c68342fb0ee33e5f69d33dbc092
  | 5, 6 => 0x4c36cc234c28fc9e4c1ae5394c0708dd4bcd9aac4bab1a2c4b8b00754b6efbe54b599fc34b4c3abb4ade08624ab73f5f4a5693664a3017274a118a6a49aebae2499b178b491920cd48bd2ea74863ded247e2191347c9c9cb479b20c4477d48ac4746f5464666209f46309d20462bb84946273e5d4616a77845afba7045a8bd714587f5f64566e809455cc2b24552508f44bd950c44b15d9044773a6f43c5029b4398e76743610e6b434f549e4339d71c4334f456431baac94317b17b42f3a2b842d3685842c8be6242c4c112428b1aff4265357c424320fc42151a2941de6b4440be3e8440b64eaa405cbf73400ff88d3fce8c433f6bed2a3f51e75f3f51e545
  | 5, 7 => 0x5adab0675ad87a0c5ab4df2f5a95d7b85a81aa225a3e50295a162b13598fa4d65965b14a5952a603594192d85849fda857ff0e8157e57aa8578a3745575c8abc57063b5156f333ba56a134ad56950457568bb9e1561661ac56033c3855c7087755b213bd555228825530e0c95507063354e4f1b35468f5fa54642b875464297c5422eae75371e5935270756052173176520ee9625202c0ed51c1916551b76970517afd6e5106702550f14fba50ea7d4250b269fe50a171c25099de3d509808c950730a9c50398416500522014fd780a94f9b31f44f5fbe2d4f58a7a74f3f26344e3dbdb84dbc82424da156524d31aef94d246e4f4cb866b34c94b2014c528696
  | 5, 8 => 0x66c91590665b496966021e5065c73aeb6593966c658da4eb658c45bb6534574964f58c5864f23adc646c61d36445364e639e2a3d6351d3b3634a8f5f633defd3633a0c4d629244576274f170626d2e2c62018ee461472187611546f6610d328760f8121c60f194b160e81d0560df8e6f60cf4d0c6056727c6006177b5ff796785fd389d35fb7e0c15fb266ab5f91f2c25f5ec21c5f40a30b5f2bc7d75f167fc35ec605845eb243555e57538a5e10cc9c5dfbf55d5dc8ae9a5d6091e95d47f8365d315aca5d1601965cebf2d75c7458cc5c5bd3925c52444c5c2efa195bfd1fac5bfa2c215bbfd7535bb27f4c5b92de5b5b639d455b3205a05b041cce5af46bed
  | 5, 9 => 0x75d59a3b75bd4054754e16de752c0ba5750cf8d074daa42974cdc14074b188e874a403a7747c071b745f7e0d7402646c73f46b387344437f733d582572bc6f6871fa25e271e0cec3719588eb716e0cf8706097c47026a4b66feaa5496fcca7ca6fb7d24d6f8cb4286f6dac3b6e65cf9e6e501a616e122ba76ddd7dd06dd349656d9fa10f6d7b1e896d4eba986d1cc3f86cfbd9886c7e17916c1c86df6ae0fd4d6ac691186a91ebdc6a592d216a47a0836a3bd29b6a13fb1669d158c26979d133697987c6691d1bce68e368a968aa9abd687dcc246850c00a68426634683ab49e6813567f680e6c0367f0ec3867d5786767d2b18067701033676f0342675f6d72
  | 5, 10 => 0x85388cc984e0bbcd847fb15d83d96b5583d449ed8380bb428348475f8312a7c3828b68038277663f821294d1819ed1158197df088107a05580ecf0ac80d97bc58071ee8780243815800c92c97ff56b007fdfd7547fbe94af7fa509d77f4dd0937f4b569d7f4188c77f3203a77f1552667e03193f7e02acdd7da316117d0eca6f7cf540ed7cec22307c4080cf7bf7f0897bdb3d107ba69b1e7b86ccb67b42b51b7b1463737ab03cba7a8a6e5a7a7d528e7a3a107e7a2aae557a1d572e7a17392b79bab35d79905bd87983218d796e1433796523337960e902790e8e9578fd1a2077d47fdb77b94d2e77351bfb7710f971770e328a76c3c1ab7689e98776688556
  | 5, 11 => 0x971cdfe196dd29ce96c59908968414389666023c96048c0695fc684895ad919695940814956c20ec95421b0195144ff094f5afb1937b4c7c9365dd17931c19b592fcfca992d8d7a592cff234928514f2923b437092235da6920174ed91d543c591b2e74991af2a8691787ef391620315915fcede90c4c046908adedb8fdd365e8f4f16de8f2ccc798eba29378de101168dc36a378d1ace428cc3cc0f8c49f3738c322c8f8c0fe4ea8be0fff48b96f1d48b812c2d8ae538b68ab6ff1c8960e17d894bc644891d5bd488f6346788e8f27e88e688b888dfaf89888f93f587cb42a687a039c08776ed1687660b59872368d086b7884586a435238672108c861e76c2
  | 5, 12 => 0xaa4df1adaa4d2edba9fe9605a9ce8b64a95d3242a9100b4ea8db13ada859e0b9a836a8bba823a0e3a7b35a76a749e656a725de7ca5bdea6ca5ae4bcfa57aa85ca53d8231a537e952a4e01856a47d9c0ba4701d22a420773fa3d7e886a3c2c81ba3c02c39a3bc7c6da383ffdda38149f7a288be1da25301fba1ac6508a1844c28a17ac769a166bda8a1429f60a113cf21a08077fa9f6242179f4bceb49e9b53f69e97fbd59e87f9809e3399329e105a449e0fcba69dbe25049dbbd6579d17a1159d004eac9c21423c9bea992e9bd1e2ad9bca12009b5f0a179b51e8ab9a1fd643998794a99913e14398e81fd9987de1f5983bf6b1975633629753e4b59748b2d0
  | 5, 13 => 0xbbec9b3bbbabf38cbb8351b9bb376bf3bb223b64ba88da41ba262c2eb9c73b9db9b29648b9844959b92c785db9276829b9200a26b898b34cb87b8ef9b79561c3b7533b50b6856760b62dc3f7b625d094b60b84aeb5d501fab5a5f3cbb57a2b82b5470e48b42aee88b387219cb3601d29b319050fb2bccb01b2a65ca3b29e5931b20f4f44b1ef0574b1de3589b1a6497ab0fe154eb0f7a18fb03f0186b0197097afe779f7afcee4dcafca80faaed891b4ae9b9f91ae914fb4ae3515a6ae2ccbb2ade4e79dad675019ac9c50e5ac8b42e4ac2c5519abf840e2ab9bc3d0ab6eb95bab6bfe48ab57b8ffab1e62ddab0c0137aada0a97aac077e9aa8d69b5aa752f1f
  | 5, 14 => 0xd848c9f9d7e489bdd6eeb9c5d6ac259ed6413f02d62831dfd548dea0d4683e24d40578f5d2702f7ad2611228d25ece11d14978b0d07f94b1d0305a9ccfbd9a91cf2631ffcec1e1d5ceb5a710ce67ce94cd81b51bcd5a0aaecc971423cb5b9228ca9a973dca5b2dedca06945cc9d6892ac892ac50c862e933c81e5991c804d00fc7fe542bc72b645cc6d3dccdc5de8145c5acb62dc5a03213c59f0ba7c586d728c467014cc3e71acfc3dc37fbc3214685c2894aaec20ac5b3c1fd1e16c18ecf8ec17a44a0c078d24fc045c3e8bff0ca51bf7a2606be910a29bd7bdb4ebd4daf73bd48a95dbcefc264bca2d123bca066bcbc9aaea5bc5c9e7bbc4b0027bc20111e
  | 5, 15 => 0xfe97b94bfe6ad069fe3fe84ffd2795f5fca003c5fb4f1b83fac9e0cefa7f2eb2fa506f3afa1b5eb7f96354b2f8f81847f7089d99f5247a5cf3079d30f210bb7ef0e0fa9af015b358ef31f482eece10a1eec6adb9ee7f2241ee23610cec6bf05beb4fee04eb4c0a73eacc7218ea5f12aaea012fdde9e83fd7e9e81aa0e95c9250e8bd0804e88d7d2de8653708e7dccff3e6b2c33de6acc5cfe64519a5e58ed121e576b9d3e4b2ea2de4a4d498e4045199e3678d9de305a550e2eba172e2950e97e23f4511e23a0310e2202f8ae1c19849e12e97f3e08ee1abdeb2a3c1de259e4fdd160560daa00e46da68d609d99b107cd975ad84d91030e1
  | 6, 0 => 0x65d7da3065acf910641460f0628cfec05c9445605c60ffd05c51afb05b9a97b05ae651205a96de705a72fd605966804058847cc0582275c057e6b8d057dac7d057b9d400577dcef0574b3cc05616d1d05427a1e05361b0c0514ee4f050397dc04b2baa504720567044b1edc0401eaf903fcce4203efc08303d375ba03d11d7e035c17b2035bd33d0352024a0301517902f6f60702ec552c02df2fce02d1281402ccca4002aaf12c029534ea0291f4ec028140a0023a23f0022a85e8021a9763021297ad01e1643001d7a7a5019ee9320171f03a01487c40012e979c012b0094010505fb0101d65e00e448e400de0b77005a20ce005880d6000c61f20000f947
  | 6, 1 => 0xc8d19f70c8240e80c7d2fa70c50d6580c2e373e0c1d021b0be869e80bdc0e820bc014940bbbcef60b8bf8310b69e3d20b43f3640b432dcd0b3ef3370b31ea9b0b2c56a00b10396d0b0513520b0511220af1c7830adf02e80aba589b0a7363370a6cdf5c0a57a28a0a5425c50a53b1a80a5162fb09e86dfb09dfeacd09d09c0609cc2b7309ca2f7909bd60210994abfa098dab74098b4d37097b2278095be3e909538d190941a120092674080923517c0912d0dc08fcb56b08c609e208950e490880b361083d430c08054bf807e7754f07c4380207baffa207a6a24307a4e73507a13658075c8d300724c6f507239e3706c7cf5b06a6168f06922bef066da5f0
  | 6, 2 => 0x137fdc2e1377275b136930db132b418d12cde9e012a2c9fe127bf8c71255020712483c3f121ab0d811fb318c11f929ee11ba513a117b9b0a1164114a115886ef1156186d1155c0941135ac7711245d8e1120911c110a812c1108d4d81100b5f310cd3776107310a910687569105f433810389a471016d69b0ffda3820ffd50880ffa72b80fb8b96f0fb695700f9401e00f7c6e260f49110e0f3c7a510f2a314a0ea38c320e9f36a90e99663f0e77035d0e3eefbb0e168d920e10540d0df988dd0df09feb0dc6a23f0dbb5ba00dbaa2400da6a8cd0d955a9e0d92fb7d0d8a78630d70857c0d4e69180d25eaa10ceb988d0ccebfb60cce63120cbf5dcf0ca0a562
  | 6, 3 => 0x1ad032d31ab15ed41aaedeff1aae3e671a7a74411a6a4a2b1a62c4691a40922c1a0df80019fcdcbd19a50bc119592c1419530258191adb7f1919933e18dd5d5318d8e3d018d5e8461869d712180f977317ed45a317ec674a17da745217d08f5317b9864b17ad4e0117933a7a1791f4f0176b1a411730b616172126541704a20716dcb76216a3bbb01683b2411673e043166418081603506515f2bee615f1ee1115e1e69c15da11fe15a524e415992122157a7b6b155fd3b7155d624a154f5d4614fb590614f99a1c14ef6d5d14ef288f14de6d0414bce90714bc681a1490d4a41458fb21144f80bd143f18e61435616114313dd814114d6713fded1713df72fa
  | 6, 4 => 0x22c2689622bc7a4a22b7863222a4b1e52264a94e22583b17222a145e220dad7421f2544021e5d39421de4b0821dce99321c873e221c3601120faef9920ada2c3209b4ff62091f630204da42d2049d2cc20487984201256331fb93f411facb8561f9ac4421f8c9b4b1f7033c91f612e861f5b91331f5905a11f35f3c21f2a5c971f1104d71efaf8d21ee02dd91eb25c731e8492181e8080ed1e78d96c1e352f2b1e3034b01e2cc11c1e1cfc8a1df9e6921ddab7b31db20a241da25f031d6753d01d3667181d26159b1cd0dba81ca3be0e1c9b95691c69957d1c4c92a51bfaded91bb76bd81b9a2bbf1b8c57621b5f9adc1b5dd4411b3427011b24daa91afb959e
  | 6, 5 => 0x29e43aaa29ce8d8629c66e5529c39fc329bf584329bc216d2976bc8a2969449b2966ff6c29344c9c291274e628cdfb6928c37e7828bc154928b930c128b59dc228a287f5285649b62842b0512802d1d12800360327ff330127f6552627ee460627b91a12279f0646274217082723449526efd9e426c9fd0f26c9b46226b5e28d2699049126872d54267dd7792648c2412633b52125f8b07325c46faf25bcf4cd25a6f9fd258bf8ee25813dcd2571b018256d9be925631d9125157a38250a51bc24c565e924c2ec54249a1512244d0a7824424416242abf5823e9c98723e7d08c23c08c0923a3d84923625ab6231143b0230ba683230353b722fc448722d8f44b
  | 6, 6 => 0x30e710b830d6ffe230ae5e9a309ce17b3073070530698f8d3053536a3052174f303c473e30147b632feb7fd12fda32892fb357da2f7931982f64e3912f45ac242f3d66202f3058612f2604472eeadd7d2ea931d62e9caf902e8b00b22e871d562e6bf03e2e3f1a9a2e2624de2dbd3bfb2dbc01f72da828e12d9fe1752d8f0ab42d532f8b2d3fc5182d35679c2d2f93d92d2f73e82d2608652d199d7d2cdde00d2cb0148e2c9f51112c999f432c7ddd602c66de412c0fb2aa2c06f89e2bf5d08e2bd5ac642ba742a72ba4da732b7765592b505de72b4d31872b3ae9632b13ed9b2ac1145c2a8ea8492a7ed6b22a63a99a2a605bb32a3176aa2a044a0f2a00f717
  | 6, 7 => 0x38a6f995389a511b38901a7f3848cab437fa585a37e606c437d8a75137a4360f377e315b376673463763c881375dfcad37400ce8373c0a2036cc900f3694bde4364e1bf93645a9003642242b361c2e5e360370a13602926e35f1639735a46f6f3544dd9d353688363511a8573502a11b34f98c4d34ef909434cad06c349424f7348c7616348c4dd43434db8e3400e6f333ce93b433b54008338ab3903380d084334da6263344745032f67c0032df595332acd744323d745e321f1ebd321321f331f916a231f4d5ad31d28e0831b01d3231a58979319f5b863169ae3c31696c163165f2213160a0e131568d0c31531556314a79173136851c31089e393101b1fb
  | 6, 8 => 0x40b2d9fb40b2c7f040a1732b4089971240594fc74054a850401bafd9400346ef4000f4103f986e383f84ea353f687b893f66c1043f51e5453ee302ef3ed68a613e0c63103e084d953da1efc83d95d1eb3d8289b63d3a40dc3d2120be3d09fca93cc4f7dc3caf80493ca7f3e73c6da0a33c19bdd03c08d0233c078feb3c032a9c3bf267513be3a3353be104923b64af123b576e793b502d9f3b2eca0a3b26d2b43b1f6be53afda5203afcc8723aec47f33ad429363ad2bed03abdc3133aad94143a85c5783a1ad8d539ffa4e039edf86139d79fc639cf7df339c54d5839ad325e399ea92c393df59a393b917b393a3b9038e899f338d3f7d838bfefaa38bf29e4
  | 6, 9 => 0x4aeed4c64adae0e14a9c29114a8777aa4a6f9d344a5be40e4a5693664a21e74b49ad0c0e499a0015498a56104963b11649258390491920cd48cde506489628e5486d4ad047bf04f0477d49e546c8754846a41d8946824c8346671f6b46309d20461675fb45f4617b45e89c5645d2da7a45af65ed4599c0a74590cb5a45812a0a457f48174576a3ab451ca487449ae759448ae4c944523371441f0b1543f29ca543d9318343aa6ef043816087433d235843380f9042c4c11242be05b742bc518e42b322a1428fccee426df2034269cd804265357c42532b6941de7e7f41de6b4441d313b241b6074f41ad424c41a5dcac418cae34418565dc41414f1c41019915
  | 6, 10 => 0x529f45c3528418ab526bdfba5232f525520a4c405202ca4351e8fa5851be544151b01c0d518b36985175969651356abd5133291d5127791151160b005113558c510fac6250fc70ea50d3c35450d272db50ae33c7507c27c9504e37ed503fa7424fcb7de04f64fde54f58a7a74f4a8af24f45f8dd4f4222d84f3abcab4ef475574eea4f644ed209c94e83d28a4e4caadf4e43bcb14e4336964e3499d14e120b6b4dae70c04da168424d7352b24d42742e4d29cbfd4d246e4f4d10ee294d0c8f744cef03354cc2d9d84cbc41564c9a35324c8021ed4c7768a74c5286964c4079e34c2186e84c1f97ab4be33b774bd2f1294b8a6aaa4b80938a4b6874b94b4df22b
  | 6, 11 => 0x5be4493d5bce2dcc5bbabc7a5b9368795b883f5c5b8560f15b5b18b55b3f2d405af1f2905ab8edb05aae514f5a8c2bac5a80eebb5a78b0445a71dad95a2e3caf59d5a41259869b555963543c5951a12259285e395916ad9959017cff58f816ee58f36f7758f2444658d02fc658c1b66f58aaa67f586edd3a58272b3457b66df3578c603c572aeae957063b5156f5181f56da3b5856d3635a56d1d9ce565eea1b56430671561d385d55fb23dd55d9e04755a2a0755518f21d550a26cb5507063354f7397e54e8324a54dfc564549adc595498a4e25483fc3e547fcbb95427fc0954070b6753f7bec453e31fd353d1407f538b0f1a535a8c1f5329f93752c71607
  | 6, 12 => 0x65fe5af165c3bc5865b8e00d652c7bf3651ee914650a93d96467c4b1643589ab641f28df63d65d6363d0bcf0638bcb0a637000c8634254ed633e846c6337c0df630cc18962ff04c262d82a1362b26b826276d57b62657a4162630fda6207cd7361dca156617c58f86174691e6173da806117e7fb60e5074d60cfa8bd608cbf1d6070ebc7605e4048604338f9604334d8602b33ae6026d5da601f0c935fe6e6e45fd741b75f917dac5f6f24805f4ea8085f32d0da5ecbf8cd5ec168625e850c2e5e81c4ba5e5e49815e39395d5def90a85d83e51d5d50e8bc5c62ba5b5c54592b5c48107e5c25057a5c16ee815c12668e5bfd1fac5bf08eea5be894ac5be879b2
  | 6, 13 => 0x6f7088e86f5181c96efdb1426ed965846ebbc7d96e059f626dfce96c6dfabc486df6530a6dda5ec46dca2add6d8541fe6d828dc86d2b11b26d13ab906d09210a6cf5da636ce311c76c9685eb6c84a0df6c605f256c0c3f446bf371d96be2e9026bca2ef06b6bf9836b38a0b66b27fb7d6b15673a6afe124a6af01f846aadf5306a8a9e796a53f1216a3bd29b6a1d3b9669fab0fc69ef469569b4314e697534116966f6646951cd9569361a1c69359069692a549a68c3667268bd3f066886623a68741d25686b7a76686a4507684bf3cc6813567f67bbcfd867b1d8386789168b675f6d726741099567254a6066e558d166da451c66b0eb5b66415376662cdfd1
  | 6, 14 => 0x77c0b9cb77748f8c772f819276ccd83976829c24767fc3f9766628aa76244b0c7620d9db7617ad4975ebfb7975e6061675d782a17553144e753efa3075374a2f751b543074c3cca174b3c6167469199774661b6e74420e7974410c4a7434244a74335148742d5f5c7402646c73f1f0ea73e384a87377f23b734bf9ab733a260d7337818972f1ddfa72cd03d6728b46707281564c725c5a2d72512bbb7219e6e87217101d71f52df671e0cec371cc71337173289e716e0cf8715e2f1b713a81df7135788a70cb5ef370bc1bad709a48e47082407770491f2f6ffab5876fe4aa2e6fe470416fd089ab6fc4a5d16fc495596fc353656fc260496f93bac36f7a9f01
  | 6, 15 => 0x82168d29821673508204658181bcd756819f81f981926faa817222ac8143d52181003caf80b1be4d809bba268091a447802701688006dffd7ffebd7f7feb15de7fd9147e7fa40e6c7f8cc0867f841ff87f710cce7f3856a27f2b3b2a7f1f75fe7ee12b0b7ec894ed7e19b3317df99dee7d62a7a17d504f137d3521fb7d31d4147ce858337c7db6987c6f84177c3a39737c23c68c7c0ec7ef7c07fc297bf4fdf17bde9db27bbfbdee7b461abc7b2a7e087b159ca27b0c15be7b0b87be7aed0da57aca836d7a8a2cca7a2ae7427a2360f279e9763a7960e902795943e07936139679074132789ff635787f01bf785ab0c47855a138783f144a780deba777d47fdb
  | 6, 16 => 0x8db76d598d07e0be8cfbaf878cf5ae908cb21b538ca2e6f18c6645748c2895978c14c4578be4cc038bd521648b90667d8b68dee98b23584a8ad0cf538aafbc5e8a8f73368a8ceb338a4708c88a37eba78a37a23a8a2872cb8a23510b8a05310a8905058a88e688b888bf4757889245b988870dd7883135b5881809a088036d4d87d99d9d87cb42a687ca4b0187a0c898875596cd8728a10886dce9bb86a7af5186a4ad4986a435238676a61686240925861d8a1285ca4d9285afaf368594a18a857e06388579c6aa855cdd6b854c6b8a852a7c4784db3f7784d5c2e88472cb3984193b0b8404a52883f41b8683b6b2f8839484ba8368e0668352bc0d82cc691e
  | 6, 17 => 0x9a413c019a10e9d39a0c505d99e3f0db99a54ddc995ed21599347ca2992b774598d99efa98c5d9dc98aced7a989fdad89880de4e986b390897c271aa977e3441976f46fc97348d9e971cdfe196ca2dd5968a18249651ae11964e0eb39620fa1795ee77e795e8efbb95a8f474953b45e195215002951c7dbf94cf9c0194c31c5a9490b9bf946a4f0c943492ea942e04ef93cd9d33936843f393451e31932c3a0c92e4abbe929caaf492917b79928a5f8392857254928514f292235da691de7895914fc9709135630090dddb71902c88488ff131f68f1154ce8ec841908ebfa1028eb098a68e84d63a8e01ed6e8deab63d8dd791838dcd129f8dcbe0b08dc44636
  | 6, 18 => 0xa750faada74d65bfa6ee5380a6d9b773a6b44ec7a6a0b495a5bf7563a5bdea6ca568b28ba55d992ea542ba15a541ae18a525a723a4ead9a6a4977c21a487ed92a4875896a44d6ddca432aba1a3def987a3cc3ac9a3c02c39a3bfc678a39eadd2a38149f7a37fac28a37f62bba2869209a21ea078a1d18da9a1851d38a145a79aa126a6f1a0ca6832a0bb1a05a0440028a034f8f49fe2fee09fd0c2e89fa9b1759f74bc289f48979b9f0c3b679ebee3af9e723cc89e105a449e0fcba69dfb7ec59d937d489d823e5f9d748a0f9d3b71db9d35794b9d0d86669d0d29209cc5f8c49cb651949bea992e9bb13ee89bb01c539b91c43e9b018c789a5338359a52c89f
  | 6, 19 => 0xb6f4b333b66bac0ab65ac316b656a56fb5fb4cdfb5bc7b5ab5bb1034b4faf66db47aa019b40686c5b3ece837b3e4f620b3d2fd2bb31a357bb2fcac0fb2bccb01b2ac341cb248a6f9b2321f7bb191b352b15bb6f5b104dc88b02121a1b0165ac6aff53db3afefa4c1afca80faaf68f4fcaf4d044faf42f712aed0c42aae966fb7ae88b300ae8418a5ae1af280ae15ea55ae0e258fadef3cafadd6f87aad9adac9ad4ada1aad2f80e6ac2116deac1ee57fac02e9f6abf1d29eab6c1705ab40559bab2926aaaacceaa4aa848fd7aa458930a9fc634aa9495659a927a646a86d9a4aa848e060a7e86e84a7be4e76a7b173aba7a8cba9a76a1d43a7686073a75864a0
  | 6, 20 => 0xc6d39360c6b4fd09c68189f7c6174aa0c5ff38a0c5f603c6c5e709e4c5d27ceac59e32cac53ba72cc5195ebac4f99a3fc4a1b11dc49b152fc4421a51c43329a6c40eaa68c3d08adcc3cc50d2c3a267e2c396190ec38d12cec3214685c31a444ac238e1ddc226b132c1c66d6dc16da085c13068fdc12f82bbc10c6171c066cd23bfd1519dbfbf85dbbf423c69bf32a9b1becbe1cebe844833be7e781cbde1813cbd91fd8ebd364348bcefc264bcd533e6bca066bcbc9aaea5bc8e829fbc8acd5ebc865b24bc6b01f0bc20111ebc01315abace8f4ebab2167bba4e1ae6b9f6c2c1b9dfe51ab9902437b97c134cb942854cb847e904b80e2ce6b7e63746b751b9ac
  | 6, 21 => 0xd6b34f7ad6927b3bd662d43bd6413f02d61d95fdd5bd9ec5d55f4066d552cbaad52d49c6d4b383a3d4af6e71d46b050bd4683e24d41b93ffd3d71f83d3ae3228d2ad1fe8d1f173f3d1e35a86d1ddf1d1d1b99176d17462e7d0cb164fd0c68d54d08351f3d028ea4bcfd813ffcfb36c8bcf988407cf937a5acf8ec9accf6702f3cf0cd2a7cf0c621fce8b0a95ce3e9c92cd7ea5d3cd5ba52bcc71c452cbdc6ef8cbad2261cb7845d1cb716e96cb5b9228cb56f506cb4b8429cb3cb264cad0e6a2caaffd9dcaa3edaac91db855c88e6be8c86d1477c84e35cbc849636fc82bbc00c7f1dd2ec7d658c7c76e06b0c756fa31c72b645cc70e3ce8c6edc9eec6d3dccd
  | 6, 22 => 0xf143b578ef7a4031ef56a7b3ef4c642bef45b81cef0cf2e3ee5c65eced19cdfced0868afec19ac9ceb60b339eadde0d5e9acd11be948456fe926e1aae83f4450e805ca1ae7ab2946e7a11462e7623220e6bd360de47b361fe4170cf8e406db61e307b065e2354b11e1c19849e1bf74c5e10bdb9ee0e21503e0c3450be0afa190e0a6e0ede0a36057e06faca1e030e0aee025039fdf16e2f0de9ad4b5de971f2bde1cd909dde9719edd60eb97dd091a9bdcf4c96cdba12a6cdb51547ddb00ae31da68d609da548d51da20d53fda01e240d9f4505dd9c826e2d975ad84d94d0915d9043403d8bda17ad87057b2d865d07ed8537c37d74381d4d6eeb9c5d6dd2d27
  | 6, 23 => 0xfed4d303fed46257feb51ee1fe6ad069fb39a5defb37e22dfaa79ad1fa8eae6ffa4cf9fdf9c9b485f94e68b7f885d502f86aae08f812dd0cf7e613a2f79089a7f6e17f55f6b8ddaff461457cf45f60c0f45cda47f42096a8f416d68ef3adac55f3079d30f2bf9c66f1ef7f8af1e63184
  | 7, 0 => 0x2a888a8429cbcfec2966ff6c28b59dc22896bdfe2823b51a27ff330127f7ce2326e19bf926cd203e243e54b42318160b21c3601121bbc3782194e8c91facb8561f337dd01ec7ac1f1c8c6d131c1307991bd883b61af698e819e066be19c50d8a19756bba18e4d82f17e3da93175bcd9e160fcc4615f49f2e15aafbc6158fceae14f99a1c14de6d0412550207117b9b0a1157e94c11517b4b112d08c510c838451016d69b0fdb77810f4215a10f37dd2f0bde243f09bd6021097b2278097385df094cab30094bde3808df91c306779f47062b20790628cfec060909e405eddccc057ad9f905427a1e0447b54c03eda5ec0349ac300345a2390257c96501264663
  | 7, 1 => 0x5af4206159af5aa05929e4ca58da824558bf552d58bbd60b58808c99583c4bcf55d9e0475580c95553f7bec453e95e62539d73c75303909051d381554eccc6904e9c2b0e4ae581bd4a08bc2349b9123c4942554648f8b064461675fb456c5a9343380f9042c4c11242b322a1428384d840f974af40a89afb4058deb63ff40e363fe1c5723f84ea353f42ac8c3eeadb903e8882fa3d1f024d3c6da0a33c08d0233b576e793afeaca0384fac783766734637397a4e36cc900f369b906333ec86d532dabc3132acd744321432e1312d15c83059e93d30521c542ffa94c52feb7fd12f3d66202ece6e812e6961b52de94cec2d7d106b2d2846762d183feb2c66de41
  | 7, 2 => 0x8aafbc5e8a8f73368a37eba787fdaa9c87ba674d837dbab6832394b5820e19378203566881454d018112a543804e88cc7ffebd7f7fe9b84c7f841ff87f3856a27d912c127d062af27cf4cfdc7c8fff5c7c7d61477c1933297bde9db27bbf2c267b86ccb67b34c34d7a58c20d7a2ae7427954ea7378e662fc7855a1387853142b77d47fdb779a9dc67620d9db74b7e80b7436c2fc7353b39b71bd70cc7199248070aa25dc7047c66a6fb56d036f74bc726d0c0ef76cee0d7a6ce534486ce0611a6c9685eb6b6a5fa76b4aab856b0cda8367cd6ed167243b1366e558d166c97f40638da07f637a6c0260b6234c604660c6602b33ae5f8491825e850c2e5cd99eb8
  | 7, 3 => 0xe7a11462e6208924e1ccd6d3e0c2ec00df16e2f0df0f4657dd60eb97dd291c64dc9e6a1eda8bdfaed74381d4d61b42b8d491179fd3ae3228d37ae575d2ad1fe8cf423319cdb0a6fccc6d2730cb56f506cb17515eca851d4cc9c5acbcc892ac50c70e3ce8c6174aa0c48a553dc2e989f0c13068fdc066cd23bfbf85dbbf0eb150bcb27791bc9aaea5bc6664cebbbc499cb9a21c18b942854cb8b5244fb817ab25b623ab40b2fcac0fb0b497b9b0165ac6aba98c89ab6c1705ab05233caa585641a848e060a4ddf391a413b06aa0165d289dfb7ec59d84e4199c7b86cd9c21b054963188df94d83cf592f789348ebfa1028e7b60388bf6bb2a8bf27ac28b160d91
  | 7, 4 => 0xff45136cfa4cf9fdf7ccf55ef7665bf7f6b8ddaff670dce5ed2fdec6ec19ac9ce875cbbf
  | 8, 0 => 0xec19ac9cd37ae5753f42ac8c14de6d04
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42890404c902880800030810180a2020501c404c502880902401010080a2020301c404c40288080a20101000000022801c405043248092220101028062020009020002038809882410130406202000042000000000c0020080000c41016200c404000284000064081800000000010820000018400000000080004100
  | 1 => 0x28084044101880812401013100220200188204493108090a0110104006202848804044031080814011013240220203004404c40108090a421011004120282182404020188090a05101340412026880c40448310808826210140448202620804044901880a0840901410092026081440411120808922410130402202
  | 2 => 0x629884048003880922011010008010284988404002044090003101000401020880c404001244082462101404c42020001c204003044080005081000411022800440400314409a0409013140620262108404d102880892071013404920262092404510088080001081000c91022088040441028808820710132406202
  | 3 => 0x3004080064081204c420200012204c4200809a005101000051026098040484008809a0031013200220248004404c131080920031010400e2022401c4044801880800240812040a2024081c404c93208099207101204062026400c4040021040980011010100220200010204000104098a071012000a202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x81020c201090c0c1040a0850904200840e003060a082040608080
  | 5, 0 => 0x1c0829608101150c1090b280020926488901e1020e040820d0430582
  | 5, 1 => 0x83c304082cd82102820208080042810a060c082032268c982e5020f
  | 5, 2 => 0x16501844688517141448624087a1406c2061e7c5043c2ca1d0418e08
  | 5, 3 => 0xc58402085410212080290c10797509ca09087420a1e9929f0c90e84
  | 5, 4 => 0x360820b0409584281830208105841e19590045800a2e48488543c586
  | 5, 5 => 0x404d991604a840cb0a020a0c18428043841e9c00f1e0c5100220209
  | 5, 6 => 0x1654204022ca06082020b023c21b0405702123d6802810789029c794
  | 5, 7 => 0x6428a041424322145188814181145c28904609c204043d0805e28580
  | 5, 8 => 0x818205081890a1e10003641830204117820c000060e9c2132e2c302
  | 5, 9 => 0x4141a51208480084c194083198c161898604203012810a0a0248209
  | 5, 10 => 0x5624b1b020458610103200411b04084833512102010c502000850234
  | 5, 11 => 0x22020b100c98a5628a094a48a0404381841610216125020906dc785
  | 5, 12 => 0x8804104821619c1e04100140e14a0f084c00446d480b0a18204
  | 5, 13 => 0x283c2090c10a021e10204283c58b08e878a720c20608182032008300
  | 5, 14 => 0x54203062cf010956107862451582002410456342032465a82768452c
  | 5, 15 => 0xaf8202005ca0f081020b06102053a3ca140e50a0f121810408001bd
  | 5, 16 => 0xc00a9d0268209202820216144040024384161012b281c1820e10200
  | 5, 17 => 0x4e642162a520bc14243022901f810808c861a20494062d7920450202
  | 5, 18 => 0x1404a2f120a1835a241022908b1b2c50105808128f3a18a0704a8214
  | 5, 19 => 0x2082020914104002c21606106840050204045430b131000f0810782
  | 5, 20 => 0x6a1032b1e10a120818004169e32b042c302085138128781160c1138b
  | 5, 21 => 0x264e3948c1020414082190a3c20f124e38208241945619b041a2c586
  | 5, 22 => 0x2a5138b082c1251608204281831416083080804584060c5af1258101
  | 5, 23 => 0x901059416043866a4c1130214204162d5840010c820c101930844581
  | 5, 24 => 0x204830f28ada04045064528081045e2a4af4a2813408081040814780
  | 5, 25 => 0x8ac2072e644821e1808724280010858b060e042030810317961e504
  | 5, 26 => 0x44192f0810484002423c5e5cd81205d58b06045ab0c740040128300
  | 5, 27 => 0x12243061004b041e64c82026c006245818608041195ebc407206c428
  | 5, 28 => 0x1058dab0450e8b084c107125820f08097800e100040810d842828d97
  | 5, 29 => 0x6a10204281010110001044aace84085cb140cac11b080012f2818239
  | 5, 30 => 0x811aab6a5092b080ca3526ac7ab12942082650102082c1140808d84
  | 5, 31 => 0x15845610b84053499728ae6170808a040808382040810256aca25
  | 6, 0 => 0xa2528010818e961410a3b9eec31d9c5023c162820616122840808502
  | 6, 1 => 0x212294a850f940810984149c0840850204a606917285023b0874127
  | 6, 2 => 0x81a2d508422840804ac508102025811d8407162d22e105010514201
  | 6, 3 => 0xb549d1d081020ab3442040960e8b0d44202095c206ac040840810a1d
  | 6, 4 => 0x3a11606087431da6745019026884a212894080a9818b15d8b094ce86
  | 6, 5 => 0x82a651080aed3b944a0a08103c5a2129583368545027421db65050a
  | 6, 6 => 0x36ec25e761a98628102011204204080425c283cebb0210d8408115bb
  | 6, 7 => 0x339453a274206094e9d1a744204b60421f2944506036220dbe115d3
  | 6, 8 => 0x81055ca2771041747087a344bc5282830408ec4d1b0128d80810160
  | 6, 9 => 0x97009ab80480408743550914204a2502450990584a38e9870812884
  | 6, 10 => 0x720914081a2042828050080423b3a12c50b010545020b289ac50204
  | 6, 11 => 0x910214327620a294e8041410a14ccbce8a081284502742048a29dc0
  | 6, 12 => 0x9c10b090829d9b082a98408ec204042821d0250a0602105bc0c20501
  | 6, 13 => 0x228f9420102010228a0dbf4c081039c21d085a2842612b02a338a04
  | 6, 14 => 0x2810ed1a428a9d5012986294408a882c10ab453484d0105140820214
  | 6, 15 => 0x114559408100c4a2eca040828204a4083840810f0b280421da2ac204
  | 6, 16 => 0xb94ed04295821b0804504080629409442270810245a63f5048a2855a
  | 6, 17 => 0xda536526a100840210a3b0810502081280b28100bb2810594d65021d
  | 6, 18 => 0x16102440810104a01285b2850551761020408ae70417a820adcaf684
  | 6, 19 => 0x201022f0810a1514102453a1020b3a242451408b8408127012c1270a
  | 6, 20 => 0x852201082c2061474204a210502e010514da7426f08742158a1021d
  | 6, 21 => 0x264504761050108ef9020212a0477c4a090810202a22820114040d4
  | 6, 22 => 0x8eceda4b4c25c28102143611e0402042267612d04094f6820818151
  | 6, 23 => 0x8100c5e76e884561008a90085bb0c284eda4282350950984b012f94
  | 6, 24 => 0xc10eda762809414502492960e843a12882681020a0c105a83a10086
  | 6, 25 => 0xe82a284da04217beb44c5c6040040c3c20404182058852294022c253
  | 6, 26 => 0x828a0408043530514553241880477628803a1020428d5d9d0b4ca04
  | 6, 27 => 0xb812e513a1288405382049c185c4a00698a03636840812881a206c07
  | 6, 28 => 0xa429d84671823b1f8ca046e10254285c081020426d764c084b42808f
  | 6, 29 => 0xda522028850edca228094084051d0811d84ea100d10275dac7710204
  | 6, 30 => 0x3344481098ca502850085054410b02102442c5053b88101762810214
  | 6, 31 => 0x28100b5b80938a1412c54086ca53080411d08122d6a621d87022c706
  | 6, 32 => 0x7611ddc76122019c1140414040d02810504ee28251081022b0944253
  | 6, 33 => 0x41228a287455b0828e847210101760435376281040810a04021020b
  | 6, 34 => 0x598ef8aa505040939d8408102042810208b624551c6ec2010870a13
  | 6, 35 => 0xa89c3092819d9d28101043612e04096823b167425308102049d44204
  | 6, 36 => 0x4e742041604201f2742280914a14a41020ab9402043a1021d7610204
  | 6, 37 => 0xb450a01cc10b840226d1d2848e819410ebb0c1315a3a1024e0811594
  | 6, 38 => 0x9455d177dc20b0409a8a77442040938094a6282043a18501b54d584
  | 6, 39 => 0xb9545943210a1b0610094a2ee9d108043813a06884036023b1674a4e
  | 6, 40 => 0x54c20408128da287420408517840c18e9dd4128d30250204da5050a
  | 6, 41 => 0x774dd9d14ec08277b40847662fbb14500fa0811d843b702162824204
  | 6, 42 => 0xc12902a2128c4b810251297e8872808a583a068040810a1d7604253
  | 6, 43 => 0x345d9404aca105f4023b0804e843a105040544b84f760e841370204
  | 6, 44 => 0x8742047714a0114129d30464a45081275308ec2040540a50eeec204
  | 6, 45 => 0x810082081159d265020229f0084081020229102040804a533a11b9d
  | 6, 46 => 0x3b4ce84b8082020810ed33a7685af610984b474a1d0938114
  | 7, 0 => 0x8529840850a14287450429162ed9c50084085023b8810252fa74204
  | 7, 1 => 0x250a14287420408502018bb6704b8ee901281020429fad530850214
  | 7, 2 => 0xa250a140850a1429f423b08129140850a7ea0ee99408502140810204
  | 7, 3 => 0x850a04a62a894281020afa28504140670a094020428502560968a14
  | 7, 4 => 0x28128842962853021291414102040850a5a0810ed10850a047610204
  | 7, 5 => 0x8ee9d2080698129445042810e8402eca140850a042852e042850a6d
  | 7, 6 => 0x3a5025c0810a539d4c204a2102453a50e942938250ac52e512852c14
  | 7, 7 => 0x970a148bb69bb0811d812810a1d2810a142812d140875d84281027d
  | 7, 8 => 0x5a08102040850a04
  | 8, 0 => 0x2850a14
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 96 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1243 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 1232 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1243 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 (range_split z5_352 z5_368))) (range_split (range_split z5_384 z5_400) (range_split z5_416 (range_split z5_432 z5_448)))) (range_split (range_split (range_split z5_464 z5_480) (range_split z5_496 (range_split z5_512 z5_528))) (range_split (range_split z5_544 z5_560) (range_split z5_576 (range_split z5_592 z5_608)))))) (range_split (range_split (range_split (range_split (range_split z5_624 z5_640) (range_split z5_656 z5_672)) (range_split (range_split z5_688 z5_704) (range_split z5_720 (range_split z5_736 z5_752)))) (range_split (range_split (range_split z5_768 z5_784) (range_split z5_800 (range_split z5_816 z5_832))) (range_split (range_split z5_848 z5_864) (range_split z5_880 (range_split z5_896 z5_912))))) (range_split (range_split (range_split (range_split z5_928 z5_944) (range_split z5_960 (range_split z5_976 z5_992))) (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 (range_split z5_1056 z5_1072)))) (range_split (range_split (range_split z5_1088 z5_1104) (range_split z5_1120 (range_split z5_1136 z5_1152))) (range_split (range_split z5_1168 z5_1184) (range_split z5_1200 (range_split z5_1216 z5_1232)))))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1562 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 1552 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1562 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))))) (range_split (range_split (range_split (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 (range_split z6_896 z6_912)) (range_split z6_928 (range_split z6_944 z6_960)))) (range_split (range_split (range_split z6_976 (range_split z6_992 z6_1008)) (range_split z6_1024 (range_split z6_1040 z6_1056))) (range_split (range_split z6_1072 (range_split z6_1088 z6_1104)) (range_split z6_1120 (range_split z6_1136 z6_1152))))) (range_split (range_split (range_split (range_split z6_1168 (range_split z6_1184 z6_1200)) (range_split z6_1216 (range_split z6_1232 z6_1248))) (range_split (range_split z6_1264 (range_split z6_1280 z6_1296)) (range_split z6_1312 (range_split z6_1328 z6_1344)))) (range_split (range_split (range_split z6_1360 (range_split z6_1376 z6_1392)) (range_split z6_1408 (range_split z6_1424 z6_1440))) (range_split (range_split z6_1456 (range_split z6_1472 z6_1488)) (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 z6_1552)))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 330 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 330 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (14253828821152167338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126451__k11_aux

theorem PEqualNP.Outside.V_meta_126451__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14253828821152167338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14253828821152167338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126451__k11_aux.upper, PEqualNP.Outside.V_meta_126451__k11_aux.lower⟩
