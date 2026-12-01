import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96155__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x757777707577777075777770757777707577777075777770757777707577777
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf5f0fff0f5fffff0f5f0fff0f5fffff0f5f0fff0f5fffff0f5f0fff0f5fffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x757077707577777075707770757777707570777075777770757077707577777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x357777703577777075777770757777703577777035777770757777707577777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x357035777777777077707777777777703570357777777770777077777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f0f5f0f5fffff0f5f0fff0f5fffff0f5f0f5f0f5fffff0f5f0fff0f5fffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357035703577777075707770757777703570357035777770757077707577777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 28, 15, 29, 15, 30, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x36dd1a13
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0f0f0f0ff00ff00f0f00000ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa88afaf9cfd0fe0afaa88d65d7772f77f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000078f9cf80fe0078000c64c5230332d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(21, 5), (28, 12), (44, 12), (29, 13), (45, 13), (21, 17), (21, 20), (28, 20), (28, 24), (29, 25), (44, 36), (45, 37), (53, 37), (44, 40), (45, 41), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57)]
def r1sG : List Nat := [21, 28, 44, 29, 45, 21, 21, 28, 28, 29, 44, 45, 53, 44, 45, 53, 53, 60, 60, 61]
def r2sG : List Nat := [5, 12, 12, 13, 13, 17, 20, 20, 24, 25, 36, 37, 37, 40, 41, 49, 52, 52, 56, 57]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc14f93ebe6f9efffff9da79
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c631e31cdf8da39
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (28, 12), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 28, 44, 15, 29, 45, 15, 30, 46, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 43, 46, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 12, 13, 13, 13, 14, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 3
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x89db9cad62a022c9162f48f2
  | 6, 0 => 0xf61649e1d43a869fb03b1c5f6356820c3e51fe3b29b5cb380b486ca2
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000f0f00000f0f00000f000f000f000f000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f00000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ff00ff0f0f0f0f0f0f0f0f0000ffff0000ffffffffffffffff00005555555555555555ff00ff00ff000000f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x498105765105432105
  | 6, 0, 0 => 0x74810e674310d673810c6b43810674381a673861067485106
  | 7, 0, 0 => 0x7438106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xffffff8004900afa01057d2488ad0aca5687f80fff0107ffa488fd0fca7e87fe0afaafe57d6d88d65d65eb2f27772f73db979e7f
  | 0, 1 => 0x2f035817801f505501a828063000fef8005b77fffffffffed888d08c24686180fd0fca7e86d80afaafe57d7f9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff800000007800003c00000000000007f80fff0007ff8000f80f807c07fe007807e03c0000c64c61632705230331c9818e2d
  | 0, 1 => 0x7f07f83f801ff87f81fc38063000fff8007ffffffffffff8000cfcce367e71d2f80f807c0000007807e03c7f9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfd283eb5
  | 6, 0 => 0xee12c54db749d50aa5d0888e992c8d556e42438269904ec9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x108100
  | 6, 0 => 0x1000000000040000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (90, 26), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (90, 74), (92, 76), (79, 77), (93, 77), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 28, 15, 29, 15, 30, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 90, 67, 67, 71, 85, 71, 75, 75, 90, 92, 79, 93, 79, 94, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 26, 65, 66, 69, 69, 70, 73, 74, 74, 76, 77, 77, 78, 78, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 5
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff87d3b0eea68476800d019e6b73c00a543806b4
  | 6, 0 => 0xfe90c564ecc79d57b6d73b30a901b347981c673a77d83d70755dd770635fad675ced9cb02045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff0000000000000000ff00ff0000000000ff00ff00cccccccc0000000088888888ffff000000000000ffff0000f0f0f0f000000000f0f0f0f0ff00ff0000000000f000f000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaa
  | 0, 1 => 0xff00ff0000000000ff00ffffffffff00000000aaaaaaaaffaaffaa00000000ffaaffaa0f0f0f0f000000000f0f0f0fffaa000000000000ffaa0000ffff000000000000f0f00000ff00000000000000ff000000f0f0000000000000f0f00000
  | 0, 2 => 0x3333333300000000333333330000ffff000000000000ffffffffffff00000000f0f0f0f0555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb18407530d4102a50101d486180aa4188205
  | 6, 0, 0 => 0x2186099d88640407630c2091d88688c2062186181d88918407620c2079d886185c062346101d886081876
  | 7, 0, 0 => 0x86184076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc000003ea3fc1fd0fe05cdd7bd4955dfffeb11fffa88af2f8e2bebe73ea3fc1ad0f805cdd7bf5975df15dcfe72f77f
  | 0, 1 => 0x5700f80bc07fffffff72f77fffffffffffffd4341c7505063fffac47ffea23ffeb11afaa88fa8ac07f42a02bcaa10afaa88
  | 0, 2 => 0xa322840a68a200014ee000577ffffffebebe70ea23018d0880
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff8000003c03fc1f80fe00ccc690000003ffc001fff0000f0f8e01e3e73c03fc0000f800ccc69719314b00cc5a30332d
  | 0, 1 => 0xff00f81fc07ffffffe30332df03ff6fe0ffb7c3c1c7f87063f030007e0c003ffc000078000f000007e000003c0000078000
  | 0, 2 => 0xf333968e6ceb4003ffe000fffffffff81e3e70ff33a5cfccd2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbeca9581
  | 6, 0 => 0xdc0183aab695d153b0c8aba1a156812683d52acc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x108100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (45, 13), (15, 14), (46, 14), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (101, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (106, 42), (67, 65), (67, 66), (71, 69), (101, 69), (71, 70), (75, 73), (75, 74), (106, 74), (108, 76), (79, 77), (109, 77), (79, 78), (110, 78), (99, 97), (101, 97), (99, 98), (106, 98), (101, 100), (108, 100), (103, 102), (110, 102), (106, 104), (108, 104), (107, 105), (109, 105)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 44, 15, 45, 15, 46, 35, 35, 44, 39, 45, 101, 39, 46, 44, 43, 45, 43, 46, 106, 67, 67, 71, 101, 71, 75, 75, 106, 108, 79, 109, 79, 110, 99, 101, 99, 106, 101, 108, 103, 110, 106, 108, 107, 109]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 42, 65, 66, 69, 69, 70, 73, 74, 74, 76, 77, 77, 78, 78, 97, 97, 98, 98, 100, 100, 102, 102, 104, 104, 105, 105]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbfcc341b2a88fee8
  | 6, 0 => 0xb0028674a3f1d657921cc3c28166842f6bd497411a971b4c12cbb948
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff00000000000000ff0000000000ffff0000ffff0000000000000000ff000000ff000000ff000000ff00f0f0000000000000f0f000000000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff000000000000000000000000
  | 0, 1 => 0x55550000555500005555000055550000000000000000ffff0000fffff0f00000f0f00000f0f00000f0f000000000ffff000000000000ffff0f0f00000f0f00000f0f00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x632155432105
  | 6, 0, 0 => 0x74a2c56b74a21674a210674a21564a2195674218567432156
  | 7, 0, 0 => 0x74a2156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffac47fff503ea2b01fca540ffffffc040003ea3fc1fca7f0af2a842bf95017375efd65ebfc5773f9cf6effffeb11010000
  | 0, 1 => 0xea23018c24400000003fbfffebcbe38afe7cc00053b8000afd4341c7501833
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffe003c00001f80000ffffff8000003c03fc1f807f00f000001f80003331a5c6162ac033168c72657ffc000000000
  | 0, 1 => 0xff33a5ce366a0000007fffffc3c3e3807e7cc000fff8001fffc3c1c7f81833
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33333333333333330000000000000000, 37, 101)] (by decide +kernel) (by decide +kernel) low_61

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (28, 12), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (90, 26), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (101, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (106, 42), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (122, 58), (67, 65), (67, 66), (71, 69), (85, 69), (101, 69), (71, 70), (75, 73), (75, 74), (90, 74), (106, 74), (92, 76), (108, 76), (79, 77), (93, 77), (109, 77), (79, 78), (94, 78), (110, 78), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89), (99, 97), (101, 97), (99, 98), (106, 98), (101, 100), (108, 100), (103, 102), (110, 102), (106, 104), (108, 104), (107, 105), (109, 105), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 28, 44, 15, 29, 45, 15, 30, 46, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 90, 35, 35, 44, 39, 45, 53, 101, 39, 46, 44, 43, 45, 43, 46, 106, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62, 122, 67, 67, 71, 85, 101, 71, 75, 75, 90, 106, 92, 108, 79, 93, 109, 79, 94, 110, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93, 99, 101, 99, 106, 101, 108, 103, 110, 106, 108, 107, 109, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 12, 13, 13, 13, 14, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 26, 33, 34, 36, 37, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 42, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58, 58, 65, 66, 69, 69, 69, 70, 73, 74, 74, 74, 76, 76, 77, 77, 77, 78, 78, 78, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89, 97, 97, 98, 98, 100, 100, 102, 102, 104, 104, 105, 105, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 8
  | 6 => 84
  | 7 => 626
  | 8 => 533
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe1b67c63df7693f89978a08b8702cc73368d9a2924333dbf1bed751b152c4c4c
  | 6, 0 => 0xc001035dbf2652afbe6b02c1bc03ea62bb782611ba05a9d8b982e015b7ef6b89b7e0c5f8b648f844b635848eb2b15729adf4fb33a778ce71a70d0bfd9794891f915a94a690423a528ed2c347868fd9ef7a1dc09073b6049072bcf00c72709a166d159aed6d0f70b369e1a08d694c82a1616ecc2a5d8f9cc95cb52d15591270ca5661982855f1f0d754d4640d51c1193f503cd6124ff2382b4fcfffad4cc9b6a64b08994f48ea874540496aa53db5d2983a5627bc366383cb36432818348d9fb031bdfc9430d6b87e2ef0d94b2de8d6af2c0753bf2a48d478275e69d91d9141561c872e41190254a017362202133958aa051f36be041b055f03eb20ac02be9c3b
  | 6, 1 => 0xfd2236c5f9034183f5af1ec9f52b1b6ef286eafdf13bb123e459dd7fdf136abbdd078eb2d59f09f3d52f7b34d493a443d16ef306cf08f621cd7d639bc8970414c4954300c440e09ac4009e3ec2a877ba
  | 7, 0 => 0x1a7c3e521a04842919dea58d19a37236198e25001931313f18a97400188f621c188b56e21827dd851771e381172ec0c117055526166030cc1623eb6e15ff762c15568145146ac20b141844ef13d58d9a139d02e912c994d31268587c1246b2cf12373fbc113d029c113908151129b4bb10ffcc9c0e150fb00cd582ae0bfe21200b81e4470b7efc6a0b7620ce0b4219de0a35e04f09ec86170975d7d209380fd40796185c0752c675072f7f9a06702c4b0657949e064302cb061fa530060a6a3f05d95f5205af99e50562d82e04bc7839045ad59204573471037872b2036661e00360411d02672d6001efc8fd01db182600fc454700ddacaa00851b47005fbf9d
  | 7, 1 => 0x32f7a62632a63d72328181fc3263c0e53105214130e893b330773b9f3052d0dd2ffe65202fee56932f2ce4cc2f0fa6db2f0117d22ea2529b2e50538c2dfadb4a2df7d7e62d682d012cd3970b2cc663a72c5edd722c56638b2c356cf62c0bc31d2bbf38c12bae6ab92bac62152b8c9e672b85ee2e2aaf75172a4381452a30658a29b3e1d928e7344628ab0abf2890692f27da2af8276891f826eefae12650a4c825b58b11258e4f99258bd4d2254d36b0251c8db0242544e923f4142323daaaca233bb5892277646120eb5d18207c9ad7201b7f3d2014f6c61fc0b4401f5c86281f3b29621ec5cdd51eb2e4f71cbdc7791cbc460c1c1b4f211be51b771b542847
  | 7, 2 => 0x53bb1952531b31dc51bb53865143c95d506a8aee5046531d50145d9c4f746b474ebea1d94e1cfbd54e03728f4deb8f024de62da14d77ae3e4cd6719a4cbe08404ca055284adcc0b24abd17144982a83a48e1b98148d1af4748a0f85a48471d1646163cbf458622fc4537fad1446036eb44442512442f350e43db183c43d6d40043c39038434123f742e5da0542aa1d8c428bfec141e127b141a6f39b414c2a244128b858410459fd3fdd1e233fbe81843f66c3a93dcec4d33dbcd7213d8e98483d0fd5443c8485333c7aba583c26095c3c1464d73bf207ad3b1581833b0067963a9dbba63a413ffd39ef957239529d453938c45d390c942a390150a3335a973e
  | 7, 3 => 0x6dd2c1906d53d52f6c8a5b1b6bdbbe3f6b9178b06b689d906b59e52e6b32bbf06a33f91d6a31dc946a0ed81b69d59c8968afb55267a26e0d679e922067608054668c6516660b6b3d65cc2a056524d4b464e4a61b64b2fce3647e4f74642310d963f4152163d2fcb863d279b5626b916462075b9761f39bf960ee0f7f60b4ef9f6051839d60504ce85feac0205fe8db155e1180a65e0501665dfc1d035dd1ec855db3298a5d81b6995c09abb45bf685265bf3cfaa5ba53bef5b4bbe165af9d14a5a968c415a537eae5a25d20559ff99ab593f69f958d65031582b1bcb580d267657acf5a356fee7b256407f0a55387c6e548918885466e7855428944e53e2c529
  | 7, 4 => 0x88fea6a88822531b87e64047875bae168694873c868e9052864f74bc85db36708577c06984b54a5f8496e31e846045eb83e9d2f583d55b4e83d54d0283b3d1098395fa12831cc39282af60f180980f6f805cd3f88003c3c77f6643967f44584d7f0d5c5f7ecfbfca7e09bf007ddf8e827ddecc1f7dc6b32f7db13de77d65569f79e783ce79a807f87911f3f07828379277d0a0647791900277322ee874d1baff7480cfe87477b3817473effc74195c6573df52927381282472edbd66725cb801722e46e57205036b71be703171b1f0f17197f3937135667e70d5e8c570c6960e708c04e070832b7b703a2d046fa374b16ed02b2e6eb8d1a76e7d88a06e13287e
  | 7, 5 => 0x9ebf4db09dede79d9d7dfc049d2e6ea19d1992669ca0039b9c8743729c542b6c9c46b5119c1267809b85aa229b771f9b9b02a3d69a604f169a5a1d339982f66d997135c6995bc4f1993a6305991a769d98640f4297acbdb197736b9c9687521c964f252a961a8d8c960465df9602e4ce95a3c70c9575994b95738f3a94e3145094be246894b41c9b944ae957943c91c7937441ff92a8f0ed9248a43492165aca920424a691c827d091beeec19199fc1391945fd990cc33c790a8b2a1909db647909c286090446a858ff1716e8e9a7dfd8e4a8ecf8e112fb38da15e9c8d382e1e8c4fa5918c384a368b21d3018b02c9b089def77f89a4f14a8973e9a48949d993
  | 7, 6 => 0xb791e011b78e6097b777c4cfb73af671b7156339b6c80653b6b87180b6a7b82db67cc0c3b5aafe23b55bb435b538a613b52a749db4e8b1fdb4493837b3ee74ddb351fe8eb2df2d80b2bd584fb2789a5bb25f9167b20b2b9ab17be717b0c681f1b0b8af4db07dc9feafa095e0af489187af153b88aeaf9361ae996afaae871c7aad89a750ace75290acab0d94ac564c50ac52b293aba17a17ab1a4f76ab00f988a999d69aa935aa2fa92cf8e1a89574a1a890d603a86f5cd3a8610c26a852ecffa82e5aaba5c41861a4655b54a376040da2d4b0bba29e7d11a1e8076da16d664fa13bc272a11191f4a0c38493a04185529f64d9839f2dd7079ef5815a9ec935de
  | 7, 7 => 0xd4a08782d46da0e1d40d082cd3b63d15d317b4a8d2a0df49d1bfd57bd17678aed0e5aa67cfd70db4cf9b1b1bcf407144cf0cfdf0cf007eb0cecab364cec118a2cebd355eceb9b6ddcdd53e1bcd97494dcd88a925ccf20270cce1d7cbcc9c318dcc1130fecb214f4fca9be243c951df9bc945605bc8a872edc832019dc7fbc8e4c7adb006c74d9a5bc72e71cbc68d27ddc68c1d0bc671ebdfc56630fac5464492c536760fc528d6a2c2ed5498c2d78657c2bb79ddc2a9e4aac1ef4465c1d4f210c18604b2c05b6139c0584cebc04b40b8c038cd43bfc77b96bfba1f23bda6d551bd500a3ab9ff00ceb9510659b934e840b89a4bd5b864182bb84bc6d0b7a1f54d
  | 7, 8 => 0xf008d9a9efb97255ee9f484bee5d2287ee0badebedb1d2a7ed87a325ed4b5bdbec951fcaec470c6eec2a2de3ebe343a3eba35667eb98f343eb50b2f4ea86bbddea4dbb54ea37daa7ea2c7e8ae9f81d79e9d2a346e9930e60e97bd82fe84afe82e7e61875e7dad2e7e759c6e4e74bdd42e73c13c8e6036a68e5f53b92e53031e4e514bc35e4d3fea7e4cb9d88e49299f2e43e378ce3fe676ce362e40fe329c42fe3264b10e2a5ceace28ffcefe2712dbce1843e2ce123dac1e0466f40e0277a65df752a01dd6ea5dadc3e8f5edb57c61adb2d59dedb15adefdaa84752da412c30d85bfd9ed7a57b10d74b9fccd68b1f59d66bf190d60f97a1d5c3fb08d5723b89
  | 7, 9 => 0xfff47b90ffd52eb8ff15231aff0e5f39fe4105c2fd6d0455fd0886c5fcef2995fc7f20f3fc699d43fbb3eaeffbaa49f4fb87c272fb763187fb3a3182fa7ade33fa56c1f2f9ff19d6f9deadd5f932cc7af90c0187f8e4b3acf88a6de2f855d03ff7aedcd5f778a92bf75b0221f64ed59cf5e3b8f1f55246cef52cd226f50fedf3f4a87c20f4999896f477ebd1f43f059df417d57ff3e928d1f3991c26f3667e36f35e7998f35013a3f2f92d24f2eaf353f1910b3ef0efa983f0c94cbff0af8180f09c7637f09ba2f8
  | 8, 0 => 0x1b7a5e6c1b5837d81b23c1681afe2ed51a7c3e521a69146e19adf713194af0fa19056fde18d249fc16d17ef2166637bb164c2c8e15ecdf7b15d5932115a1501f1526407d14e4c63813b9b29913172ba712f68416127e084312034bf411f2fca411aa665d10cf47f7100673930fd78a7a0fc3b1df0ef1230d0dcb36fc0d82bce40c5d09e50c51f0e90a7b81a90a6e173a0a39349c0a1fa6d609de22d109d68ccf09c00ece08f35af208556bab07db97c8078c2302072f7f9a069910f8068a022605dedabf04dcbd2404c0635404763c4a0449746d03d0bed603b7b65302c61e3b029f3d03025d084f011ae94c00e490f200e34df100ddf2a300cfb35b00274461
  | 8, 1 => 0x3c1a0eb13ac240543a93fdb63958a0f338e13390379bce5137839df3375cae673758d8c135758c3a353ad8eb351f28e734fd8f943415ef4933c660013396ca9332f7a6263291bf9d31cd2cc2316461b030f503c12ee480802ecb0af82eaf12402e5ad0f42e4d59812dbc729b2d85324f2d0125432b7606152b1fd4852adb030f2a4383fa29d9da5e29bd37e2298a64c9292cd5a028e43b1e27700177263c19f4262af7ce2629e4ba258b0893254a64ef25050bbd24ebbc0224582c8423c8f7f12370a16a22a83ace224ab559213adaef20d44a15209f6777208272391f598dcd1ec5cdd51e1b06c51dedaf2f1de624271d29cf891cf51ab41cb620801c429a3b
  | 8, 2 => 0x5e10b92b5df314645dd1ec855d2f97c55c4f4d0e5c09abb45be9bf4c5b642e405b104e755abc8ed05ab1743c5a3189ca58afec95586cdc5d56f6dacc56e4d5185648323b55cccda355b56957547a381d53064a7252f4ce4052d9dbb352c743404fd860234f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984c8e231b4c197ce34beff0934bcdef574a3e12424999d4f84982a83a47aa86504747e7a84729fcca4719203d466ebc01460f732745b2e2034553225e455186bb454ab35b44fac76444bce07c43b5b67d4328eb014291700b4210a9cf416b83fa41063c8740fbaa5140c7e70740bb7374404f1c0b3fa2db913d5b38783d421e443c82caf53c5a8742
  | 8, 3 => 0x7a4a86af79eac4a4796de2c779413ee2787a46d2775fe21d7703944875ae762f75a33844757c98e9757993917506df3b748f851c744b2fc67433b9e773f2d57473effae7739aba4d716e180b6ffad12e6fe334a96def1a866ddf9bf86ce1db266ccba2d86c9dac1a6c3fb0cc6c2af9786bdfc9916aad1ab56aa61561696c7d4d686b79bd67fd978d67f4ec4c67c3833566b339fd66a00faf66963696668492776673a3f365a3f96a658d4dec6589e6d0657e3cb1653f8376640b0b2163edca6b6310ce0162d2117962d0a3806256236e61c4ca0961aab76f615fcb71611f4c9560de9ed75fe8db155fbbd8765f9ce01e5f0070025ec4e5225e76f40d5e48a008
  | 8, 4 => 0x925f47ca9222e770916cbbed90bdf75290bb5efa9089b0019016997d8f7e85b78eb3789d8e1fc5208d8d8c8c8cf9d90f8c564a1f8b44b64e8af104c38abc432d8a59084f898adeb0891d8b738836d17687d44ae6879fc4ff878f7c0086ca8c49869920c38679d8ee863e8dca85e9baae8552cf17851b079685096e75847d64f584554d618379858d82912c53826e74648245fc6c81a96b4a80f84f0980bf2f2980761e008059a252801f52e97fdacc907fd7e9037fd0a08c7f8cb91c7f3218677f07cb617e66cd0b7e439ce07e29b6107df89e587ddf8e827dbe67387c0430ef7be06ce07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a72d595
  | 8, 5 => 0xb1bc45b3b07988ffafe6373aafb0ccd5afa9f389afa28bfeae13f666ad3efc7bad2cf3eaad2b887facc76628ac905a35ac857047ac0707d9ac040c56ac03c689aba938e9ab8dad2dab8343f3aaab0016a9dcb0daa94a8339a850758ba8249728a7d6ccb2a787170ba7325707a69ea38aa575175ba54897d8a4219285a2dc573ea22ad984a1227608a11191f4a02f27bea01ea3699fe86e8d9fdffdca9f7083209f665d639d4346a79c2c93259a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f98a02c33989343b7988a940b98258e84980b9786971b78fa96d0746a96bfd52d95f6170295beaa369575775e940691dd93ef512a92e0a5cc
  | 8, 6 => 0xd7575791d744e4e4d7202886d6d9413cd6c7618ad5a17579d5785759d4029aa7d3360f72d303e22ad2ef6187d0cad57ccfa4cb5dcf7e006acf539ec1cb9ed109caa8a944c926dd4dc88e04d1c6961c3bc5abd254c4c3a943c423cc4ac401c7bcc3c94e1ec35c2706c31a71ffc2838668c1c961a3c0c0db85c01f313fbffa6377bf043721beaa9bedbe46a967be3cff8dbe33af47be137c31bdadf2e6bd248dbdbceb6dddbcb2b5c1bb8c1028bb83bc3dbac7e909ba7e2584ba6412eaba5dd02cb917cd8fb91526ddb7f3667ab7df36a2b777c4cfb7304f88b6e81122b6b87180b624cd16b5f3d32ab398956eb359fd8cb3491b5db2eae545b288bb04b1c03c6d
  | 8, 7 => 0xf3b5d1abf2d80fa1f2510bcaf1ef38d0f1551f9cf110d2ecf0c94cbff08bbb4af023cf4bef8f5aa1ef463ff4ec02065ceb9a0147eb6e52dfea52f08fea37daa7e9c11186e98d012ee98519f3e955a311e90c618ae85b1d81e8509b6ce815afe5e7f91fd6e7b46f4be7ab06f8e6838adee6666fb2e646e807e5b9d19ce5b3348ae54a75efe5439b84e4ee52bee48b24f7e39c45fae3008e4ce2b31bb3e2699555e1daa23be1b418c1e145aa89dfdbee33df752a01df333469def13f23deea97d0ded08536de2370f6de19c3cddd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3daa5403eda3e4308d980a4dad92f797bd8a058a1d83ae811d76b586d
  | 8, 8 => 0xff42f187ff1600c5fe1aa226fdcbb131fd6e0111fcfd74c7fc481500fbd7cab9fb8c9ad2fb7f6cb6fb615ed6fb443382fa3b72c5fa15893bf9305a69f7705476f5fca222f5d284e5f50052a3f4d53b27f4a87c20
  | 9, 0 => 0xfbb07c3ff1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb4be817fb398956eb2f317faac905a35aa83b7faa11191f49222e77085e9baae7be7163e6aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013dd5d1c13d421e4436c21e23343d60ba30be63352efa42272eaf12402a92cbe415d59321120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffff0000ffffff00ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffff0000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffaaffaaffaaffaaffaaff00ffaaff00ffffffffffff0000f0f0f000f0f00000ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000cccccccccccccccc8888888888888888ffffffffffff0000fffff000ffff0000ffaaffaaffaa0000ffaaff00ffaa0000ffffffffffffffff0000000000000000
  | 0, 2 => 0xfffffffffffffffff0f0f000f0f0f0000ff00ff00ff00ff00ff00ff00ff00ff0ff00ff00ff000000ff00ff00ff000000ffffffffffffff000000000000000000ffffffffffffffffffff0000ffff0000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffffffaaaa000000000000000055aa55aa55aa55aa55aa55aa55aa55aaffffffffffffcccc0000000000000000ffffccccffffccccffffccccffffccccffffffffffff00000000000000000000
  | 0, 4 => 0x33333333333333333333333333333333fcfcfcfcfcfc0000fcfcfcfcfcfc0000f0f0f0f0f0f0f000f0f0f0f0f0f0f00055555555555555555555555555555555ffffffffffffffffaaaa8888aaaa8888aaaaaaaaaaaa8888aaaaaaaaaaaa8888aa55aa55aa55aa55aa55aa55aa55aa550f0f0f0f0f0fffff0f0f0f0f0f0fffff
  | 0, 5 => 0xfc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffcccccccc0000000000000000ffffffff00000000ff00ff0000000000ffffffff00000000f000f0000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 6 => 0xffffccccffff0000ffffccccffff00000000000000000000ffffffffffffffffffffff00ffffff00ffffff00ffffff00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cc88cc88cc88cc88cc88cc88cc88cc88aa00aa00aa00aa00aa00aa00aa00aa00f00ff00ff00ff00ff00ff00ff00ff00f00ff00ff00ffffff00ff00ff00ffffff
  | 0, 7 => 0xfff0fff000000000fff0fff000000000fff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000ffffff00ffff0000ffffff00ffff0000aaaaaaaaaaaaaaaaaaaa8888aaaa8888ff00ff00ff00aa00ff00ff00ff00aa00ffaaffaaffaaffaaffaaffaaffaaffaaaaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 8 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffffffffff0000f000f000f0000000cccccccccccc0000cccccccccccc0000ffaaffaaffaa0000ffaaffaaffaa00005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ac3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cccccccccccc8888cccccccccccc8888ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 9 => 0xfff0fff0fff00000fff0fff0fff00000ffaaff88ffaaff88ffaaff88ffaaff88ffffffffff00ff000000000000000000fff0fff0fff0fff0000000000000000099999999999999999999999999999999fffffffffffff0f00000000000000000fffffffffffffffff0f0c0c0f0f0c0c0ffffffffffffffffaaaaaa00aaaaaa00
  | 0, 10 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffc0c0ffffc0c0ffffc0c0ffffc0c0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ff00ff00ff00f000ff00ff00ff00f000fffffffffffffffff000f000f000f000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffaaffaaffaaffaaf000f000f000f000
  | 0, 11 => 0x44444444444444444444444444444444333333333333333322222222222222220000ffff0000ffff0000ffff0000ffffffaaffaaffaaffaa0000000000000000fcfcfcfc00000000fcfcfcfc00000000ffffffffffffaaaaffffffffffffaaaaff00ff0055005500ff00ff005500550000000000ffffffff00000000ffffffff
  | 0, 12 => 0xffffffff88888888ffffffff88888888ffaa0000ffaa0000ffaa0000ffaa0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffff0000ffff0000f0f00000f0f00000fff0fff0fff0fff0fff0fff0fff0fff0ffff8888ffff8888ffff8888ffff8888dddddddddddddddddddddddddddddddd
  | 0, 13 => 0xfff0fff0fff0fffffffffffffff0000ff00ff00ff000000ffffffffffffffffaa88aa88aa88aa88fcfc0000fcfc0000fcfc0000fcfc0000ffffffff0a0a0a0affffffff0a0a0a0affffffffffffffff000000000000ffffffffffffffffffffc0c0c0c0c0c0c0c0fcfcfcfcfcfcfcfc0000000000000000
  | 0, 14 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000f500f500f500f500f500f500f500f500000000000000ffff000000000000ffffffffffffffffffff3300330033003300ffaaffaa00000000ffaaffaa00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 0, 15 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505050505050505050505050505fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffff5555ffff5555ffff5555ffff5555ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ff88ff88ff88ff88ff88ff88ff88ff88cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 1, 0 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f80f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fccffccffccffccff0000000000000000ffffffffffffffffaa00aa00aa00aa0000007777000077770000777700007777aaaaaaaaaaaa0000aaaaaaaaaaaa000000000000fcfcfcfc00000000fcfcfcfcffffffffffffffff8888888888888888
  | 1, 1 => 0xff00ff00ff00cc00ff00ff00ff00cc000000000000000000fcfcfcfcfcfcfcfcffff0f0fffff0f0fffff0f0fffff0f0f11111111111111111111111111111111fe00fe00fe00fe00fe00fe00fe00fe00ff00ff00ff00ff00ff00ff00ff000000ffffcc00ffffcc00ffffcc00ffffcc0000ff00ff00ff000000ff00ff00ff0000
  | 1, 2 => 0x3030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfcccdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0000ffaa0000ffaa0000ffaa0000ffaaf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fafafafafafafafafafafafafafafafaffffffffffffffff1111111111111111ffffffffffffffffa000a000a000a000
  | 1, 3 => 0xff00ff00ff00ff0fff0fff0fff0fff07070707070707070707070707070707ffffffff00000000f0f0f0f00000000088aa88aa88aa88aa88aa88aa88aa88aaff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffffffffffffccccccccccccccccecececececececececececececececec
  | 1, 4 => 0xf0f0f0f0f0f0f0f0f000f000f000f000aa88aa88aa88aa88aa88aa88aa88aa88ff0aff0aff0aff0aff0aff0aff0aff0affffffffffffffff000f000f000f000ff0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a00000fcfc0000fcfc0000fcfc0000fcfc0000000000000000ffffffffffff0000ffffffff555555550000000000000000
  | 1, 5 => 0xffffaaaaffffaaaaffffaaaaffffaaaaaaaa8888aaaa8888aaaa8888aaaa8888ffffffff000f000fffffffff000f000ff5f5f5f5f5f5f5f5000000000000000000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00eeeeeeeeeeeeeeee0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 6 => 0x55005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffffffffffffffff00ffffff00ffffffff03030303ffffffff03030303ff00ff00ff00ff00aa00aa00aa00aa00ffffffffffffffffff00ff00ff00ff000fff0fff0fff0fff0fff0fff0fff0fffffff0055ffff0055ffff0055ffff0055
  | 1, 7 => 0x3333000033330000333300003333ffffaa00ffffaa00ffffaa00ffffaa0000000000fff0fff000000000fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffffffff00ff00ffffffffff00ff008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cff55ff55ff55ff55ff55ff55ff55ff55
  | 1, 8 => 0xffff0000ffffffff0303ffff0303ffff0303ffff0303ff00ff00ff00ff00fc00fc00fc00fc000000fff00000fff00000fff00000fff0ffffffffffffffff0000000000ff00ffffffffffffffffff0a0a0a0a0a0a0a0affffffffaaaa8888ffffffffaaaa88880000000000000000ffaaffaaffaaffaa
  | 1, 9 => 0x33223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccaaaaaaaa88888888aaaaaaaa88888888ffffffccffffffccffffffccffffffcc
  | 1, 10 => 0xffff0a0affff0a0affff0a0affff0a0affffffffffffccccffffffffffffccccffffffffffffffff5050505050505050ffffffffffff8888ffffffffffff8888ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00fc00ff00fc00ff00fc00ff00fc008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fffff0000ffff0000ffff0f0fffff0f0f
  | 1, 11 => 0x55ff55ff55ff55ffaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffffffffffff0f0fffffffffffff0f0fffffffff0f0f0f0fffffffff0f0f0f00000000000000000ffffffffccccccccfffff000fffff000fffff000fffff000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffffff0000000033333333
  | 1, 12 => 0xffff000fffff000fffff000fffff000fbbaabbaabbaabbaabbaabbaabbaabbaa55ff55ff55ff55ff55ff55ff55ff55fff5f5f5f500000000f5f5f5f50000000000000000ffffffff00000000f0f0f0f000330033003300330033003300330033ffffffff0f0f0f0f000000000000000000000000ffffffff00000000ff00ff00
  | 1, 13 => 0xfffffffffffffffff0c0f0c0f0c0f0c0f0f0f000f0f0f000f0f0f000f0f0f000ccccccccccccccccddddddddddddddddafafafafafafafaf000000000000000000000000ffaaffaa00000000ffaaffaa0000000000000000fff0fff0fff0fff0007700770077007700770077007700770000ffff0000ffff0000f0f00000f0f0
  | 1, 14 => 0xf000f000f000f000f000f000f000f00000000777777770000000077777777ffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00ccffffffffffffffff0055005500550055ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f0005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 1, 15 => 0xffffffff00000000ffffffff0f0f0f0ff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ff00ff00ff00ff00ff0fff0fff0fff0fffffffffffffff00ffffffffffffff00fffffffffffffffffa00fa00fa00fa00
  | 2, 0 => 0xffffffff00550055ffffffff00550055ff00ff00ff00ff00fa00fa00fa00fa00ababababababababababababababababf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc54545454545454545454545454545454ffff00ccffff00ccffff00ccffff00cc000000ff000000ff000000ff000000ffccddccddccddccddccddccddccddccdd
  | 2, 1 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a80055005500550055005500550055005503ff03ff03ff03ff03ff03ff03ff03ff88ff88ff88ff88ff88ff88ff88ff88ffff00ff00ff00ff00ff00ff00f000f000ffffffffffffffff0303030303030303f5f50000f5f50000f5f50000f5f500000000000000000000ffffffffff00ff00
  | 2, 2 => 0xffffffffccccccccffffffffccccccccaaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffffffccccffffcccc57575757575757575757575757575757ff03ff03ff03ff03ff03ff03ff03ff03faaafaaafaaafaaafaaafaaafaaafaaa0000000000000000eeeeeeeeeeeeeeee
  | 2, 3 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceeccf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a000a000a000a000a000a000a000a00000ff00ff00ff00ff00f000f000f000f0aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 2, 4 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffff0f0fffff0f0fffff0f0fffff0f000000000555555550000000055555555ffffffffffffffffffffffffffff0000000000000f0f0f0f000000000f0f0f0f00000000000000005555555555555555ffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 5 => 0xffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffffffffff00ff00ff00ff00ffffffffff0f0f0f0fffffffff0f0f0f0f
  | 2, 6 => 0xffffffffffccffccffffffffffccffcc22222222222222222222222222222222ffffffffffffffff5555555555555555fffffffffff0fff0fffffffffff0fff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffeeffeeffeeffeeffeeffeeffeeffee00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f
  | 2, 7 => 0xffffffffffffffffffffffff00000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 2, 8 => 0xffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00fffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffff00ffffff00ffffff00ffffff00ffee00ee00ee00ee00ee00ee00ee00ee00ff00f000ff00f000ff00f000ff00f000
  | 2, 9 => 0xfffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffff55555555ffffffff55555555ff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 2, 10 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffff00ff00ffffffffff00ff00fffffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ff00005555000055550000555500005555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 2, 11 => 0x30303030303030303030303030303030000000000000000000ff00ff00ff00ffff00ff00f000f000ff00ff00f000f000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffff0f0f0f0f0f0f0f0f33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00
  | 2, 12 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfaf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffffffffffffffff0f0fffff0f0ff00ff00ff00ff00ff000000ff000000
  | 2, 13 => 0xffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x68080a010028100c0e0080140e040300016a0d02018180b5050180a010028240c010002140e060280400a040180802005
  | 6, 0, 0 => 0x88540c01110218241103004420860881002001006182215008003e1860904408010f021822040e804001c6090440c010d8218221503004001a60c8540c01000618241102018180b6068100c170080182411008002c086088540c010005181a1302018000b6090440c100002181a0f0300400086
  | 6, 0, 1 => 0x881802001806182411178b85a086088545801000218221503004002b6088543a00138218222a0301402006088180a29008018221d0080050186038100c0112021822040e8004e1860c8104c0600021822150e80448086088544a0100021822040e804481860885402001002181a040300400236
  | 6, 0, 2 => 0x1f8f87a0100021832040e80400186038e40c010002181a1303014020061e0540c0100061824110101402006068100c011d8218223a0e80400086068e40c011c02186e040e804000861b0442a1d0080186a1503004001860381802001402180e04030004e08609044683319021824111880400086
  | 6, 0, 3 => 0x9044080625821822040e804004a6068100c490080181a040300400486068108e0200801826040300c02006038100c01200018220403118020060c8103a450002180e04008003e0861a9100c010002182411020048608609044084200021822040e90400086068100c0120031832150e80400086
  | 6, 0, 4 => 0x894c3a0100021822150e804001861a8543a01000218140403148020061a8103a010006181a042880400086088540c0013861824110314002006088740200180218224f1e804000860881054060002d81a4e0300400086088540c0100135826150e80400086090f87a0100131822150300448186
  | 6, 0, 5 => 0x1e0103a010002181a042a95000086038108e0600801878150e80400086
  | 7, 0, 0 => 0x904408060017810e120201802002e971c241102004002004384822040300476087090442a010007c10e0d1a8103a0100021c22042d8180224043834220403000160872d044081d0080010e12089640c0112021c6c0d1a8100c010038440c0500800b00870904472060095c10e12088100c0111021c00110a8740200043034ac040300400087
  | 7, 0, 1 => 0x90440801348003ee12088bc0c01001a1cce11030040028043844081503004001870901000270f97410e1233010680100021c2411020940200043844080632990b008706844c43d0080010e120218c02000f821c2411030004e2804384822621e8004e0870918408060089010e12088bc02000f821c2411030001628043848220403180be087
  | 7, 0, 2 => 0x3919808060080010e12089c4020038021c241102018020037b844086e030040008709044080600800dae043601802002c021c2411020d002002e39ac2204008003e08709010aa2e0017410e1202018026900175c1a110207402000c3848220403004006a71b0487c040300400e12008003e282e821c24110207402240438485e0600800ba087
  | 7, 0, 3 => 0x904408062900400e0d308100c0100021c225b03004002804384822043c000ee087068d472060080010e1208810ec0100021c241102018022426384826110301402007068442a1d0080010e12330100c3300021c24113a8180224043864080600800e80870904408060009ce6e1102004481f2c021c6c0d088540c01003844085b030004e087
  | 7, 0, 4 => 0x90443a01000a010e123d818f4002e821c1a1302004001f04384822061e804004c709044fa3d0080010e3609044c43d00801c1a7c02018022404384822040e8004e087090f808060080098e1208810680100021c1a111d0180200043848c206008005008709044f67a0007c10e0403004485d2c021ccc0403004005804384822790300448087
  | 7, 0, 5 => 0x881054470300400e11020004e1f2c021c241102004008604384408010007ce8087090440c01000a10ae12088100c0142091c24040300400830438482204008b43e087088540c010020810e1102018020040821c24110201802801238482204009fcfc0870684408060080028e0d098100c0120001c2411020b002000438d82404008003e5d7
  | 7, 0, 6 => 0x904408063223010e11020180200351d1c241103004003004384402000f8a0b00870904516060080010e0d088100c0100131c1a114501802000438480806008b4ba08702018c6010016010e0d448100c0100021c24110201802402bb8482204030045a687068440c010022010e111781802002c021c224f020180200043848088700800ba087
  | 7, 0, 7 => 0x90440892009fc10e12088100c0100245c0c01000a0ba5804384822040300400907068451e060080010e11021545c002c021c2411022380c010038342239030046408709018c6050080010e1102018026900161c24111c8186427043848220600800504c706844f2060080010e04030004e5d2c021c2411310f402002638351a040300400087
  | 7, 0, 8 => 0x90440c054c80400e0d0c8100c0100061c24110201930640438482204008003e4d709044082e0025c10e12088180200400a1c1a110201802004238482296031e8000870904408064a89010e1102074024500021c241102018008413b848080600801280870684408060080100e12088100c0120031c6c12088103a0100384822044980400087
  | 7, 0, 9 => 0x90440c010027c10e120881002004f021c22044e804001f043848cc0403004005c71b04408010007cb0e120201802002e935c1a1102018482704384822040300538087089ec0c7a0016010e0d1a81002000f821c246c1781802000438486a1503004000870904536060080010e12088180200420a1c241102004009a043834220403004001a7
  | 7, 0, 10 => 0x90442a060080030e0d08811460100021c2204030045a580438482204008903e087088110e010016010e36090447206008c9c08064e804005d0438d8080600800ba58709010aa6c1700010e0d08818022414021c24040300400a204384822061209c5008706a8422040300400e12088100c0112281c260403004007404383432150300400087
  | 7, 0, 11 => 0x684408062080010e120881002000faa5c1a110201802220438447e04008003e0870904408062480400ea8088100c0141021c243e02004001f043848220423a9c0200709044080600890d0e12088e40c0153021c2411020180200243848225303004000870684408010007c30e12088108e0200801c241152804001f04384822040300400a47
  | 7, 0, 12 => 0x90449c060080010e0d088104a0100021c6c12088100c2413b8495e04030055c0875684408060080010e120201802002eaa5c224402018020004383422060009c500870904408062900448e3f0201802002e821c1a110200400200438342215008003e0870904408060089158e0d0c810aa0600021c24110300400ab04384822aa0300400087
  | 7, 0, 13 => 0x684c08470300400e670881002000f821c240436018022d04384822010007c500870904408060089056e36090440c01120a1c24112a8bc5c00043848222f030040008706844081d0089010e1208988020058821c2411020004e1f04384822041a00448087092c008060080010e114d81802003a021c6c0d088100c0112384822040002c3e087
  | 7, 0, 14 => 0x904408005c87c10e670201802002e821c24111c818028419384822060080050687091887a010017410e1208ae00c015b821c2411022d80200043834320403114000871a8100c01001d010e0d5a8100c0100021d68110201802000438342204030040068706844080600800d4e1208ac80c01002cdc2411590100c0005b84808060002cba087
  | 7, 0, 15 => 0x1b0342204030004ee1208988a43d00801c22040300400bd04384822045e00400087088193a050080010e0d088100c0100129c1a1102018a40100384822390300400847090440806290004ee12088100c3312021c1a11021d802000439ac22040300400087090440801002ec10eba088540c0100021c2411021440200043844e4040300448087
  | 7, 1, 0 => 0x90440c050089010e12088187a3300021c1a1102018020015b8d81a1103004002870918408010007c10e5a088100c0141021c22040300400740c38340806008017e0871b04822060009c50e0d098540c0100021c1a1102074002704383422041a0040008706af808060080010e110216c02000f821c2411020d0002704384822062900400287
  | 7, 1, 1 => 0x89c808060009c10e1208b140c0100021c24040300400c40438442a0600800e8087090445e06008b410e12088100c010030dc241102004001f613834220416004000871f0100c010016010e12088180200140adc085b03004005d043834221d0080050087068100c020080010ec1088100c0100021c2411600100c0100384822340080050087
  | 7, 1, 2 => 0x89887a010016010e12021b00c0112021c241102248fe270438482206198005008754044080600b2410e0d640100c0100021c220403000165804381d640403004000870881054060089010e0d02018020063821c2411021545c2d0438482204030045a0870684408061980010e1139018020014021c1a110300400300438498c040300400087
  | 7, 1, 3 => 0x686408060089010e3609044083400801c24111c804641f04381002000f974b008709044f2010007c10e1208a48027f14021c22040a874020004383422060280400087000442a060080030c12088180a0013821c24110201800cf0438482204030059c0870904408010007c98e120881002cd66021c1a1102248027f04384822066580194087
  | 7, 1, 4 => 0x68d42a060080010e0d08a6c0c0100021c241103194c8280438342204008013408709045a63d0080010e1208b480c0100021c243903004645d043834220403194c8087091e40c010017410e12330100c0112021c24110200400d104384822042a950000871b03422040e80400e120201802002e931c24d00201802000438346a040300400187
  | 7, 1, 5 => 0x90441e060080010e12088100c0112171db612088100c01003835b4040300400087090445e060019010e120881002004207dc241102364020004384822040300400d870935c08010007c10e12088100c0112061dac110a818020004384822040300400d570881054060009c10e120881002004007dc1a04031500200043b5022040300400087
  | 7, 1, 6 => 0x88100c1d0080030e12088100c010037dc2411020904e1f04384822150300448087090100c0100210bae12088100c016f021dba11020740200043848080600801005d76e044081d0080010e120984408060002dcc2040300400580438482204438045a08709010d8060009c10e0403274c60100021c222a030040028043848220600a7050087
  | 7, 1, 7 => 0x919808060009c10e1208818f40071021c1a110a81802000c38482204008003ee170904402240f8a010e1102018020070021c2411030f402002e38d8241102248027f70904408552900400e1202018c60112021c1a1902018002704384822390314802007090445e060089010e0d0881002240f821c24111c8d00232043848d8060080050087
  | 7, 1, 8 => 0x90440c01000a030e111c9c80c0119021c2411528180200043834080600800700870901802241417410e1233018020014021c2204720180224043834781503004000870904408551709010e12088100c0112021c2215030740200043848220403004d2247068640c01000a010e1102018020071821c2404030904e5d04383422530300400087
  | 7, 1, 9 => 0x90445e060009c10e0d0881000270f821c24110300400e9043848080600801d0087088e40c011916010e12088540c0013821c24110300400282e3844f20600800b00870939c08060080010e12088100c1700801c24110201802e60438482239030cc6408709044720600b9410e12088107a0116821c1a110201802002e3810b66c0300400087
  | 7, 1, 10 => 0x68100cee0080010e360904408011207dc1a0403004000c0438480c6300800500870904408067680010ed6088100c4500021c24113d818f42404383422010007c500870904408010007dd8e1102018020075821c24110009c3e280438d82404360180200709045d4040300400e0d088bc0c0100021c24040318c002704384408d900800e8087
  | 7, 1, 11 => 0x6864081d0080010e1208bc40c0100021c2411030040028043848220449005e0087088100c0100210b0e12089540a0100021c2411310f402000438482206009a4002870904408340099010e0d098100c0112021c24060009c505d043844080600801005871b03432040300400e0d08810aa2e00021c241102019de01003834220403004d2007
  | 7, 1, 12 => 0x881802241416010e12088103a0100061dea1103004002804384822060080050f470896c5e060080010e12088100c01003cdc240403004005d34384408061209cb0087088100c01121d010e120881002000f9a1c22040300c0200043848220443804480871b048080600890bae3609198080600801de41102018020004384822551700050087
  | 7, 1, 13 => 0x90442a1d0080010e12088100c01001cdc6c12088bc0c01003848220403004002371b0342204008003ee1102154b62e00021c6c120881000270fb8d824110a8180200709044b2060080010e0d089ec0c7a00021c24110214802000fb844722a03004000870904408f80300400e11020980c0100021c24111e80400f7043844080600801ec087
  | 7, 1, 14 => 0x68440806008b410e1208811fc017e821c24111d01802000438482204030b44e08709045f801003ec10e12020d002002e821c1a110221c020004384822fa03004000870684c0c01000a010e36090100c0013975c24393301802320438482204008003e2b71b04822010007c50e1202018a40100175c1a13020180027043be422150300400087
  | 7, 1, 15 => 0x68100c010040410e12088100d0000021c22060009c50580438440c01000a0e8087090447206008c8b8e113901002000f821c2461021540c000438482206008b450087090440806008909ae110201800273a021c2411438040028043bfc22040300400087090100c010017456e3609018020014175c24110201802246ab84822040300400c27
  | 7, 2, 0 => 0x90447206008c810e120881402000f821c2411020180303043848228a0300400087090100c330017410e1281018020014021c241103004008804384822750300400087390100c010017410e11020193a0112021c6c110201802242c3834220403004001c706a3408010007c10e1208811240116821c1a350201802240438482204198003e087
  | 7, 2, 1 => 0x89c808340080010e121f0100c0112021c241102194c81f043834220403004004d70684c081d0080010e12088100c0182821c2411590180a010038480c0500800ba0870684408d90080010e0d088100c0112061c1a7c020180200043aa022040e80400087090460801000a010e1202248027f2e821c22042d818022d043848228f0300400087
  | 7, 2, 2 => 0x881054010007c10e12088100c0100211c2204032740027043834221503004480871b04408060009cb0e126b8100c0100021c6c110201802003a38346a04030004e0870904408341980010e12088100c01122a5c22040314802002c3848220600800504d71b0482204030045ae111f8100c0112021e0e1102018020004384823060300400087
  | 7, 2, 3 => 0x20a80c010017410e12088100c0b12021c2411858180200043848086c008003e087088193a01000a010e3608818020014161c2204150180240003848220403004010a71f8f808060080010e12024240c0112021c1a35030040028043844081d00800e80870881068010016010e1208818a40500801e1012088100c01003848080632990ba087
  | 7, 2, 4 => 0x9044080600c4c10e0d0c81002000f821c241189018020004384822621e8044808709010d80600800d0ea109044080600801c241102444027f043844e404030cc00087090642a060080010e12088110e013f821c24110201a20010038482204030061e0870904408061209c10e1208818023287021c241103004010d04384822060080218087
  | 7, 2, 5 => 0x88100c330016010e00088103a010006181a110300400280c38482204033984e087088fc08060009c10e1102018a42900801c2404008903e5d043848cc04008003e087090f808060009c10f17088540c0100021da861020180200043848220600c5a2a0870684408060009c30e67088100c0112021c241103004482804383628040300400087
  | 7, 2, 6 => 0x90447206008e010e120881802008d821c241103004002854b848220403254000870904408010007c30e12088100c018d021c1a110a81800270438447e0600800500870904409190080010e11310fc7a0100021c1a1102018020054b84822048c00400087090f80c01000a010e12310f87a0100021c1a040300400ae04384822045180400087
  | 7, 2, 7 => 0x241102004001f2e38440892009fcb0087
  | 8, 0, 0 => 0x9044080601004000880904408063280400a98090440892008003e088000342204030004e087090440855030b80008806844080600800c80880904408068e80400088090440806008017e0888b8482204030044808809044720403004c8088088100c013d000b00880904408060080238088090440806008022a088090440801000903e088092f822040300400088090440c010007c50088
  | 8, 0, 1 => 0x904640040300400088000482204008003e08709011240600800ba088000d824110201802247090440806008904e088088100c01000a0b008809044089603004000880904408068f80400088090108e063180400088092bc22040300448088000342206008005008709044080653804000880904408068f004000880004822060009c50087090100c0100090ba088090440c010019050088
  | 8, 0, 2 => 0x8b8482204030004e08809044080600802460880904408060080244088090447204008003e08806848320403004000880904564040300448088093202204030040008809044c4040300400088090440c650080050088090440806008018e088089ec080600800b0088908482204030040008809044080600900480880684408063280400088090440806328004e08809044080600b3400088
  | 8, 0, 3 => 0x92bc2204030004e08809045f804030040008809044080693804000880906422040300448088000482204031480200793044080600800b0088090440806008024a08809044087103004000888b84822060080050088090e4080600800ba088090440847032640200809044080600801e008806c5c220403004000881b048220403004001f809044080600800640889203422040300400088
  | 8, 0, 4 => 0x6844080600900000880904408062a00400088090440806200004e0880904408062000016088000d824110300400287090440c010009c500880003422040e80400087092bc220600800500880004822041a00400087000d81a110201802007940482204008003e088068440806008004e08809044080600801ee088000d82411020180027709044091103004000880904408870300400088
  | 8, 0, 5 => 0x904408069600400088090440806009fcc80880904408069580400088090440806008025408808811240600800b008809045640600800500881b0482204031940200809368220403004000880684564040300400088090440c0120000500880904472041a00400088088100c0100090b0088090456404030004e0880904408060080192088068482204008003e0880904408060080252088
  | 8, 0, 6 => 0x48220449004fe087068440815030040008809044080600801980880906422060080050088088e4e40403004000886e048220403004480881b45c241102018020080904408061e80400088090440855008003e08809044080600890be0880904408fe0300448088090642204030004e088000482204030cc00087094bc22040300400088090440806008025c088094b422040300400088
  | 8, 0, 7 => 0x9044080600801f60880904664040300400088090440801001fc3e0880904408060080166088090440806008b8480880904408060080262088088e4080600800b008809044080600800ae08809044080600802600880904408060080070088090440806008005a0881b0495e110201802008000482206028040008709010aa0600800ba088090447204030cc000880904408550300400688
  | 8, 0, 8 => 0x9044080600800180886e8342204030040008809044f604030040008806b70220403004000889b848220403004000886e0482204030004e088090440806008026c088090440878008003e088090440806008026a0889a04822040300400088090100c01001fcba08806848260403004000880904408069980400088090440806008005008809044c4041e8040008800048220403194c8087
  | 8, 0, 9 => 0x904408470300448088000343204030040008709046760403004000880904408063000400088000482204008903e0870904c2204030044808809044080600800e80881b048321102018020080904408010007cee0889d0482204030040008809044093903004000880684408060080104088088108e064e8040008809044080677004000886e048220600800500880904408060080270088
  | 8, 0, 10 => 0x904472b20300400088090e4cc040300400088091887c040300400088090440c01000a22a088090440806008c8480889f8482204008003e088090440ccb008005008808810aa0600800b00889f04822040300400088090440c01170005008800048080600890ba08709044c40403004480889e8482204030040008809044080600800fc088068440806008b80008809044093c0300400088
  | 8, 0, 11 => 0x904c22060080050088090440806008012e08800048222f0300400087000342204008003e08709044089203004000880004822040009c3e0870004822150300400087090440801001903e0881b37024110201802008090100c010007cba08809044094003004000880904c2204030004e0889f848080600800ba088090440806008004808809044c4061e80400088089887e040300400088
  | 8, 0, 12 => 0x48220403004d2007090655e04030040008806844c4040300400088090448e0600800500880004808060009cba08709044c404030004e088090440806a080400088090100c0100190ba0886b048220403004000880004822010007c50087068486a0403004000880684408470300400088088100c01001fcb00882d04822040300400088090440847030004e08809044720403004005c8
  | 8, 0, 13 => 0x92342204008003e088090440806a20040008809010aa6c0300400088090d422040300448088068440806008006408809044080600802020885d048220403004004d8090440865008003e0880904408060080286088000480c01000a0ba087090440806000c84e08809044c4060080050088095082204030040008809044720403004640880004822042a8b80008709044f2040300400088
  | 8, 0, 14 => 0x6848221503004000888b848080600800ba088090440806009e84808809045700403004000880904408060e8040008800044080600890b00878b8482204008003e08809044e206008005008809044080600801c40880684822040300400188090100c6500800ba0880904408064c804480880904408061e8044808809514220403004000880904472040300400088090440c01000c850088
  | 8, 0, 15 => 0x90d42204030004e088a484822040300400088088100c010007cb0088090440c3d009e8000880003426040300400087090440c01004a450088a404822040300400088000d8241102004001f7090468e04030040008894048220403004000880904408010009c3e0880904409460300400088091f02204030040008800048227b031e800087092bc2204008003e0885d04822040300448088
  | 8, 1, 0 => 0x33848220403004000880904408061e8004e08809044094a0300400088090d42206008005008809044080600cd448088000482204030045a087090456404008003e0880004822044380400087090440806008021c088000d8240403004005d709044087d03004000881b04822620201802008090100c010009cba0885404822040300448088090440801200003e0880904408060089050088
  | 8, 1, 1 => 0x440c01000a0b0087092c8080600800ba088090440c9900800500888b848220403004002b8090440c3d008005008809044094b03004000880904564040300480008090100c0120000ba0880004408060009cb008709044f604030044808800044080600800e808709044aa2f03004000880684408064c80400088088100c0100190b00880684408061e804000881b04822040300400328
  | 8, 1, 2 => 0x5d0482206008005008809044c40403004004c80953c22040300400088a704822040300400088090440c013d0005008806ae822040300400088a684822040300400088090440806300044808809450220403004000885d0482204030004e088090642204008003e0880904408550300400088a604822040300400088068440806009e80008809044080600800e0088090440806008014c088
  | 8, 1, 3 => 0x91582204030040008809044080600800fe08854048220600800500880904408060009e6c088a984822040300400088090440855238040008809044080600802a408809044080600802a208806aa0220403004000880684408060080050088540482204030004e0880904408060009c50088090440806008015c088090440806a800400088088100c6500800b00880949822040300448088
  | 8, 1, 4 => 0x9044080600801fa088090440892030044808857844080600800b0088000346a0403004000870904408063c0040008806844080600800e80881b0482204030f4020087c84822040300400088090447206008006408809044f6060080050088aa04822040300400088090440806008016e08809044080600c580008806844f60403004000881b0486a11020180200809044f604030004e088
  | 8, 1, 5 => 0x8ac8080600800b00880949822060080050088000482204030044808709044095803004000881b2e824110201802008090440855030045a0886e048080600800ba088088100c0120000b0088090440806ab80400088094982204030004e088090440806008010832809044095603004000886e0482204008003e088000d82204030040058709046aa040300400088088100c010009cb0088
  | 8, 1, 6 => 0x9044080600802bc088090d42239030040008809044095d03004000880c844080600800b0088090100c0117000ba08806844080600800480880957022040300400088090440806000904e08809044720403004480880904408010056c3e0881b2a0241102018020081b04822040300400288000342204030040018709044080600802b4088090440801170003e0880956422040300400088
  | 8, 1, 7 => 0x6b034220403004000880904408551e80400088090452406008005008809044080600801180880904472061e804000882d0342204030040008809044080600802be0880904408060080108088068440892030040008809045700403004480880003422150300400087090440806008003e0881b048227b0201802008090440892030004e0880918422040300400088090440c010009050088
  | 8, 1, 8 => 0x684822040300448088095082206008005008809584220403004000880019c220403004000870004822060080050087090440847008003e0881b04a4c1102018020080004822621e804000870904c22040300480008090440801668003e088000482204030004e087090440960030040008808ac8082a03004000880904c2204008003e0880004822040300016087091f022040300448088
  | 8, 1, 9 => 0x904408061a0040008809044080600802c4088090440801000c83e08809044720600800500880904408064c00400088090440806328040008809224220403004000880904564042381802008090108e0600800ba08809044083d00800fe08809044085503000c8088068447204030040008809044080602804000880004808010007cba08709044c404008003e088090447204030004e088
  | 8, 1, 10 => 0x9046ca04030040008800048c2040300400087088100c0117000b008809044080600802c80881b04822044901802008920482204030040008809044f6390300400088090100c01000c8ba08809045f804008003e0880958c220403004000880904408550300448088a6048220403004480881b048220403004002480684408060e8040008809188080600800ba0880923422040300400088
  | 8, 1, 11 => 0x9844080600800b0088b38482204030040008809044083d008003e08809044080600891fa0880684408550300400088090440855030004e08809044080600801620881b0482239020180200809044089203004fe088090d42204008003e088090440806008916e08809044096603004000880004822040e804000870684822060080050088090440806009fc48088068482204030004e088
  | 8, 1, 12 => 0x8988080600800b0088000482279030040008709044085549004000880904408062900400088090100c9900800ba088090100c3d00800ba0880904408013d0003e088088108e0600800b0088090440c01000a1940880904408064c804800080904408010007d9808809044aa0600800500880004408010007cb0087090440c01000a0e00888baa022040300400088090440899008003e088
  | 8, 1, 13 => 0x90440806290f4020081b034241102018020085d048080600800ba0880904408010007df608809044082f030040008806844080600800fe088088100c01000c8b0088090100c013d000ba088090440806001fc4e088090440815030040008809044080600802d0088090448e06028040008800048223903004640875d0482204008003e08809044080600801ca088000100c0100174b0087
  | 8, 1, 14 => 0x90440806008903e088aa0482206008005008809045a604030040008809046d4040300400088090440c018b00050088000482204030040080708810aa5b0300400088b4848220403004000887c834220403004000889f848220403004480880684822040e8040008806844080600914000880906422042a81800088540482204008003e088090440c01001fc500880904408010007c50088
  | 8, 1, 15 => 0x9044080632800c80886e848220403004000880904c220423818020080003422040300448087091ec080600800ba08809044080600802d8088000482204030904e0870904408fe03004000880904408060099048088b5848220403004000881b04822042a8180200854048080600800ba08809044f604008003e088090100c01000a0ba08809044089200800fe0880004822040300400847
  | 8, 2, 0 => 0xb7048220403004000880904408060009c3e088088100c9900800b0088088100c3d00800b00881b048220403004007f806cfc2204030040008809044080632804480889f8482204030004e08809044f604031e80008809044096d03004000881a844080600800b0088094982204008003e088092d4220403004000880904408060009eb408809044080600801040880004822060089050087
  | 8, 2, 1 => 0x90440806658040008809044080600802b60889f848220600800500880904408060009ebe088068440806008003e088
  | 9, 0, 0 => 0x94982204030040008809044f6040300400088540482204030040008809044080600800500885d04822040300400088090440806009e80008800044080600800b00870904408064c804000880904408061e80400088090d422040300400088090440806008006408800048080600800ba08709044c40403004000880904408470300400088000482204008003e0870904c22040300400088
  | 9, 0, 1 => 0x8b84822040300400088090440806328040008800048220600800500870003422040300400087000482204030004e08709044080600800c8088090440806008003e0889f84822040300400088000482204030044808709044080600800fe088090440855030040008806848220403004000880904472040300400088000482204030040008709044089203004000880904408060080048088
  | 9, 0, 2 => 0x90440806008b8000886e04822040300400088090642204030040008809045640403004000880904408060090000088000d824110201802007090440806008004e088092bc22040300400088
  | 10, 0, 0 => 0x4822040300400087
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffdbc63ffffdd3fffb622bcabcabcbfc3c57d2bfc57d7f9cfa8fa8fa8fff035a1ac535a1fe03ea3ea3ea3ffc0fe87f14fe87fe0fffffffffdbc635f5aff35f5b622bcabcabcbfc3c57d006057d24885cd5cd5cde4f9facbd62facbc9df15f15f15cf0ff3979cfb3979e7f
  | 0, 1 => 0xffffffffffffffffffdd3fffffa3fffffffff6f18d7d6b74d7d6d88fffffffffdbc63ffffffffffb62315f15f15cf0ff397806039784085cd5cd5cde4f9ea4b522ea4a49dffffffffff6f18fffeb74fffed88fffffffffdbc63ffffdd3fffb623fffffffffffff80040408000000
  | 0, 2 => 0xffffffffffffff5f5add35f5fe2156956956803fca9554e8a95007cfa8fa8fa8dbc03fa1fc53fa1b603fffffffffffd880040408000000fffffffffffffffff0183ffe9223fffffc0024a10fffffff0004900fff000fff49423ffe0083ffe922166966966b93d8ea57560ea57268
  | 0, 3 => 0x50d50d50d00f0ea0b500ea0a018e56a56a568f33c91548f89151e1caf2af2af2db0615f4aff15f5b623fffffffffffff800404080000003ff3ff3ffc3cff1ff8fbf1ff867ffffffffffffff80040408000000fff5cdfffedfbffffd6affffdbfffffffffff6f1880040408000000
  | 0, 4 => 0xa32a32a321b06053429d05343623fffffffff6f18ffffffffffed88af2af2af2ff0615f4aff15f5fe20ea0ea0ea30f00c686304c686180fffffffffffffee5f53aee5e59ff15f15f15cf0ff3979cfb3979e7fc00c00c003c300e007040e00798143543543493e7a82d403a829277
  | 0, 5 => 0xfa8fa8fa8fff03fa1fc53fa1ff80300300303902443021884307214c57c57c573c3fce5e73ece5e79febcabcabcbfc3c57d2bfc57d7f9cffffff5cdf6fde00101020000003fffffc0024a10fe87f540004900ffffff000928435a1ad50001240015c15c15c003f01780eb017801f
  | 0, 6 => 0xfff5cdfffc9c23fffd6affff922000000000000007ffbfbf7ffffffffffa8ffffff23ffffcd3fffffa2bcabcabcbfc3c57d2bfc57d7f9c5cd5cd5cde4f9facbd62facbc9df003003000f0c03801c103801e60aa5aa5aa5ff00d5aaac5d5abfe0c15c15c15c90ff01780eb017927f
  | 0, 7 => 0xffaffa00092843ff5fff00012403fe8003fe92508ffd0020ffd2488aa0aa0aa0ff0015a0ac515a1fe03fffea3fff6f08fffff34fffed88c57c57c573c3fce5e53ace5e59ffea3ea3ea3ffc0fe87f14fe87fe0ffffffffffffffffffffffffffff15f00315cf0c83979c303979e68
  | 0, 8 => 0xffffffffffffff5f5aff35f5fe73fffffffff6f18d686b54d686d805cd5cd5cdc0c03acbd62facb8003fffffffff6f18ffffffffffed886a56a56a5c330dbaadc1dbab878c3003003039024430218843072145cd5cd5cde4f9facbd62facbc9dffffffffffffffb97dcfbb979e7f
  | 0, 9 => 0xffaffaffadbc63ff5fff3ff5b623ffffb7fffffeffffffbfffffffffffffffa8fff4200101020000003febfebfebfffc800404080000006656656652739cb6a5a3cb6a4fdffffffffffff3c80040408000000ffffffffffffff5f587a35f5da73fffffffffffffb97dc70b979e68
  | 0, 10 => 0xc57c57c573c3fce007140e007983ffc303fffb52cfffa1a8ffff69cfffffffffffffffffffffffffffebc8302bcbb42c57d21a857d769cfa8fa8fa8ffc03fa1fc53fa1fe03fffffffffffffd686b54d687f80af2af2af2ff0f15f4add15f5fe23fffffffffffffd686b54d687f80
  | 0, 11 => 0x188188188c0c03081840308180028ca8ca8c86c1810508701050c08000fff000b6bdc001ff7c0016ddffffffffffffff80040408000000ffffff00092843ffffffc0012403ffffffffffffffffffffffffffffa8fa83a8d3c03fa1fc531a1a600000003ffdb5ef0000000fffb6ff
  | 0, 12 => 0xffffff445b6bdfffffffca4b6ddfffc003ffd2508fff8020fffa488ddfddfddffcfffedff7efedff9fd11511511490e7292948b2929277fff000fff494235f400835f49223febfebfebfffcffd7ffcffd7ffcfff445fff6d7bfffe52afffedbfdfb5fb5fb79fe7efaf78fefaf3f7
  | 0, 13 => 0xa5e52aca5e01fffffffffff6f18fe87f54fe86d80fffffffffffffee4b736ee4a79dfffc003ffd2508fff8020fffa488ffffff40592b4fffffffca0b258ffffffffffffff80040408001277ffffffffffffff0c187230c1c853fffffffffffff80040408000000
  | 0, 14 => 0x50d50d50d00f0ea0b500ea0a018ebcabcabcbfc3c57d2bfc57d6d88ba8ba8ba8ffc035a1ac535a1fe0000000000090e700000000001277fffffffffffffe52129525203603fffffc0024a10fffffff0004900af7af7af7ff0fd5feaffd5fffe7c148148148003c01500e8015001c
  | 0, 15 => 0x8528528523c0f045423e04547870420420420030080040008000000ffaffaffaffff3ff5fff3ff5fff3ffcea3fff2f08fffe324fffe588fedfedfedfff9ffebfe7ffebffdd62162162393c0ea07500ea07260fedfedfedfff9ffebfe7ffebffdd73573573793e7eb2f58beb2f277
  | 1, 0 => 0xef7ef7ef7ff3fdffefffdffffffd43543543403c3a82d403a8280635df5df5dfe4ffe00101020000003fffffffffffffb805c50b801e60000bba00092840001ad50001240315f15f15c60183979cfb3978c08000000fff6d7bc0000003ffedbfffffffffffffffa92d4cba929277
  | 1, 1 => 0xfa8fa8fa8fff03fa1fc53fa1ff8000000000000007ffbfbf7fffffffff50dfff49f2ffff508fffe93ac8808808800c0004802040480180fa8fa8fa8fff03fa1fc53fa1ff83ea3ea3ea3ffc0fe87f14fe86d80fff588fffedf23fffd483fffdba015c15c15c001801780eb0178008
  | 1, 2 => 0x3fb7fb7fb7ffe7ffaff9fffafff77ed7ed7ede7f9fbebde3fbebcfdc003ffc002daf70007fdf0005b77af2af2af2ff0f15f4aff15f5fe73bdfbdfbdffcff7ffbfff7fffffffffffffffffffe12109121200603fffffffffffff90048509001e00
  | 1, 3 => 0x57057057000fca5e53aca5e01fc420420420030080040008000000ffffff000928435f5aff0001240115d15d15c90ff29794eb297927ffa8fa8fa8fff9ffa1fc53fa1ffdd4354354340300a82d403a828000ffffffffffffffacbd72facbc9df77f77f77ff3fffb7fdfbfb7fe7f
  | 1, 4 => 0xaf2af2af2ff0f15a0ad515a1fe03117117114f0e73929c9b3929e77fadfadfadfff0ffabfc5ffabff8ffffffffffffff802c0438028003af2af2af2ff0f15f4aff15f5fe70003ffc002daf70007fdf0005b7700000000000001ffefefdfffb623fffffcea34f1080040408000000
  | 1, 5 => 0xfffc57fff7d7ffffe73efffefbff15d11715cb0ef39794ab397967fffffff0059284fffffffc00b240efeafeafebff3c80040408000000057057057000fc05e03ac05e007fea3ea3ea3ffc0fe87f14fe87fe0ddfddfddffcffe00101020000003ffffff15efafffffffff397df7f
  | 1, 6 => 0x3a83a83a8c3c031a18c131a18602bcabcabcbfc3c57d2bfc57d7f9cffffffffffffffffffdd3fffffa3fffffc0024a10fffffff0004900fa8fa8fa8fff02e017042e007983ffffffffffffffe87f54fe87fe055f55f55f00ffea5f53aea5e01ffffc003ffd2508fff8020fffa488
  | 1, 7 => 0xa320001204000029500002403fff003ffdf5c8fff9c30fffbee8000000ffa6d7b00000003ff4dbf2bcabcabcbfc3c57d2bfc57d7f9c50d50d50d00f0ea0b500ea0a018fffffffea3ffd0ffffffffe87fe054d54d54d24f9ea4b522ea4a49dfea3ea3ea3ffc0fe87f14fe87fe0
  | 1, 8 => 0xfe7c0016ddfffc003ffd2508fff8020fffa488fa8fa8fa8fff03fa1fc53fa1ff80003fe8002daf40007fdc0005b74fffffffffffffe001010205e007ffffffffffffffa82d443a828063ffffffc57bebffffffffce5f7dfc00000000000007ffbfbf7ffffff
  | 1, 9 => 0xa32a32a321b06053429d0534362315f15f15cf0ff3979cfb3979e7fd5fd5fd5f3cffee5f73eee5e79fd01501501400c3282940328280635df5df5dfe4fffadfd7afadfc9fc1141141140027012808b0128017c57c57445343dce5e73eca4a69dfffffb7fffffeffffffbffffffff
  | 1, 10 => 0xfff405fff4972fffe508fffe93affffffffffffffffffffffffffffffffffffffffff1a18d131a18603fffffffffffffffffffffffffffffaffaffaffff3ff5fff3ff5fff3ea3ea3ea3ffc0fe87f14fe87fe054d54d54d24f9ea4b522ea4a49dfffc003ffd2508fff9423fffa4eb
  | 1, 11 => 0x11fe8ebd1ff867f15f15f15cf0ff3979cfb3979e7ffffffffffffcf3fffffffffffe73fffffebcbfe3cfffffff57d7f9c00000000000001ffefefdacbeddfffea83ffffd08fffab34fffff88af2af2af2ff3fd5f4aff15f5fffffffffffffffff800404094d0488
  | 1, 12 => 0xfff005fff4942fffe008fffe922f9df9df9dcfcff3df9eff3df9fff3ff3ff3ffc3cff1ff8fbf1ff867efeafe80024a10d7d6bfc0004900000000fff6d7bc00000035f4da70048048048001800500600050008ffffff50d92f4e00101020000000000003ffdb5ef0000000fe836e0
  | 1, 13 => 0xffffffffffffff5e1af735e1fe52bcaa82bcbfc0857d2b3457d7f885cd5cd5cde4f9fbebde3fbebcfdf57f57f57cf3ff80040408000000000000fff6d7bc0000003ffedbfc00000000000007fd3fbc7fd7ffc0120120120006001401800140020003ffc002daf70006bdc0005b14
  | 1, 14 => 0x50050050000c00a000c00a000c000002ee925080000000d6d2488ffffff045928dfffffffc04b245ffffffffffffff812c0cb8128017fffffffffffffe00101020000003fffffc0024a10fffffff017c91ffa8fa8fa8fff03fa1ac53fa1fe01eb5eb5eb70fc3eeaf707eeae1e3
  | 1, 15 => 0xffffff00092843ffffffca0b258efeafeafebff3cd7d6bfcd7d7f9c2a02a02a0c30011a08c111a18603eb7eb7eb7ffc3feaff17feaffe350850850800f02a015002a000183ea3ea3ea3ffc0feaff17feaffe3ffffffffffff63ffffffffffffa3ffffffffffffffe87f54fe87fe0
  | 2, 0 => 0xffffff00092843ffffffc0012403ea3ea3ea3ffc0fe87f14fe87fe0c57c57c573c3fce5e73ece5e79febdebdebdffc3f57fabff57fff9f3a83a83a8c3c031a18c131a18603ffc117ffd252ffff80abfffa49f000057000000dc000032c000005d73573573793e7eb2f58beb2f277
  | 2, 1 => 0xc57c57c573c3fce5e73ece5e79fc000000000000000000000000000057057057000fc05e03ac05e007d15d15d15c90ff29794eb297927ffa8fa8fa8fff03fa1fc535a1fe03fffffffffffff80040408000000bfa000bfa494235f400835f4922000000000000007ffbfbf7e87fe0
  | 2, 2 => 0xffffff5cdf6fdffffffffacbeddf15f15f15cf0ff3979cfb3979e7f057057057000fc05e03ac05e007ffffffffffffffffff5ebffff6ff3a83a83a8c3c031a18c131a18603ea3ea3ea3ffc0fe87f14fe87fe0ef7ef7ef7ff3fdffefffdffffffc00000000000007b7bdbb7b7fe7f
  | 2, 3 => 0x8d28d28d2fc0f14d4a7e14d5f873737737737f3e7fb2fd9bfb2fe77af2af2852be0f15f4aff04557c72002002000f00010008101001e00057057057000fc05403a0054007315f15f15cf0ff3979cfb3979e7faf2af2af2ff0f15f4aff15f5fe72bcabcabcbfc3c57d2bfc57d7f9c
  | 2, 4 => 0xaf2af20c0f60d15f4aff10c1ec53ffebcbffffd3cfffabfcfffff9c0000003a84140000000031a08203fffffffffffffffffffffffed8800000050d0070c0000002a0a018c000000000000046823044686180ffffffddffeffffffffffedffdfffffffffffffffffffffffffffff
  | 2, 5 => 0xfffffffffffffffffffffffffffc0000028c82408000000014d0488fffffffffffffffff73efffefbffffffffffffffffb7fdfbfb7fe7fcd7cd7cd7fc3fdedef7ededff9ff14b14b148f0fc3951cf83951e7cfffffffffffffe05f03ae05e007ffffffd4364bd3fffffffa82c963
  | 2, 6 => 0xfffffffedfffdfffffffffebffde04a04a048601810508701050c08ffffffffffffff1a18d131a18603fffffffebfffcfffffffffd7ffcae0ae0ae0ff0915e0ae715e1fe53fffffffffffffffffffffffffff00050d00000b0c001500c000018c000000000000028294032828063
  | 2, 7 => 0xffffffffffffffffffffe0012403ffffffffffffffffffffd7d7f9cffffffffffffffffffffffa1ff83ffffffffffffffffffffffffffffe8fe8fe8fff93fe1fe73fe1ffd3ffffff002fad0fffffff3805f60fffffffffffffffffffffffffffebcabcabcbfc3c11508f81151e1c
  | 2, 8 => 0xffffffffffffffffffffffffffffea3ea3002fac0fe87f143805f60fffffffffffffffffffffffffffebca14abc9f43c57d08f857d3e9cc57c578523c0f0e5e73ec4547873ffc15fffd253ffff80ebfffa49fd88d88d88fcf03e81f443e81f983ea2a83ea3fd00fe82b14fe87f80
  | 2, 9 => 0xfffef7fffff7ffffeffffffffffffffffd623dbd0fffffffea07b60ffffffffffffffffffffee5f7dfffffffcea34f10fffffffc686980fa8c00fa87d703fa07043fa0fb83fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdffefffffffff7ffffff
  | 2, 10 => 0xaf2af2aa0ff0415f4aff15a1fe03ea3ea1623dbc0fe87f14ea07b60fffffffffffffffebff7ffebffdffffffc15e4a3ffffffff017c91fffffffaa0ff843ffffffd5a1fe0000000015c002f0000000017801f0003a8000828000018c10001040377f77f77ff3fffb7fdfbfb7fe7f
  | 2, 11 => 0xa32a32a321b06053429d05343620000000000000001780ab017801ffa8fa8aa0ff803fa1fc515a1fe03ffe14bffdf53cfff88f8fffbe9cfffffffffffffea0b510ea0a018e8828828806c001480a141480d80fffffafffffff3ffffff3ffffff3a83a83a83fcc07e83f147e87fe0
  | 2, 12 => 0xffffffffffffffffffffffffffffbcbbcbbcbfcfc7fd3ffc7fd7ffcffffffffffffffff5fff3ff5fff315f15f15cf0ff11508f81151e1cfffddfffffdfffffff7efffffbff15e14b15cf03c39788f83979e1cfffffffffffffffffaff3ffffe73ea3ea3ea3ffc0fe84000fe82480
  | 2, 13 => 0x3ffffffffffffffffffffeb2fb77fa8588fa8edf03fa1d403fa1db8315f15f000f0d03979cfb3801e60ffffff0c0f68d3ffffffd0c1ec53fffffffffffffffffffffffffffffffff852be8f3ffffffc4557c73fffffffffffff91548f89151e1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff00003ffff803ffe00003c03c03c3fc3c03c01fc03c7f9cf00f00f00fff000000000001fe03c03c03c03ffc0fc07e00fc07fe0fffffffff000000f007f00f000003c03c03c3fc3c03c000003c00000cc0cc0cce0e8b8c9c60b8c9c14b00f00f00c705d1818c791818e2d
  | 0, 1 => 0xf03f03f03fff77f07f803f07ff83ffffffffc000003c000003c0000fffffffff00003fffffffffe000300f00f00c705d181800018180000cc0cc0cce0e8800000000000003ffffffffc0000fff8000fff8000f03f03f0300003f07f803f060003fffffffffffff00000000000000
  | 0, 2 => 0xfffffffffffffc0f000000f1fe03fc3fc3fc003fcffc7ffcffc007cf00f00f0000003f01f803f000003fffffffffffc000000000000000ffffffffffffffffe0003ffe0003fffffc0000000fffffff0000000fff000fff00003ffe0003ffe00000cc0cc0cf839de0df07de0df04d
  | 0, 3 => 0xf0ff0ff0f00f0ff0ff80ff0e018cc30c30c30739ee42727ae420e4e0f00f00f0000000f007f00f00003ffffffffc705d00000000000000303303303e3e77907c9e7907c737fffffffff83a200000000000000fff0ccfffe0e8bfffc60bfffc14bffffffffc000000000000000000
  | 0, 4 => 0xf33f33f331f17473639f47363eb43f03f03f00000e3e71fee3e00000f00f00f0ff0000f007f00f1fe00ff0ff0ff38fa2e7e7386e7e71d2fffffffffffffc6060000606000300f00f00c00001818c791818000cfccfccfc1c1886f836186f838cbc3fc3fc3ffffffc3fe03fc3ffff
  | 0, 5 => 0xffe03801c003801ff003003003038020030018003070100000000001c07000001e000038303c03c03c3802003c01fc03c7010ffffff0cce0e8800000000000003fffffc0000000fc07e000000000ffffff00000000000000000000003fc3fc3fc003f03f81ff03f801f
  | 0, 6 => 0xfff0ccfff00003fffc60bffe00000000000000000ffffffffffffffffff00ffffff03ffff803fffff80000000003fc1c00000780007f8c000000000e0e03801c003801c10300300300070401800c001800e2000f00f00fff00c00e000c00ffe0c3fc3fc3ffffff03f81ff03fffff
  | 0, 7 => 0xff0ff000000003ff1fff00000003fc0003fc00000ffc0000ffc0000000000000ff0000000000001fe03fffc03ffc0000ffffe00fff8000c03c03c031c17460600006060003c03c03c007040fc07e00fc00e20f03f03f03fff77f07f9e7f07ffb700f00300c70401818c001818e20
  | 0, 8 => 0xfffffffffffffc0f007f00f1fe73ffffffffc0000000000000000000cc0cc0cc000038c9c60b8c80003c0fc0fc0c0000fc1fe79fc18000cf3cf3cf3e31846f636146f7c6c7f0ff0ff0f80611f18f811f1f0310cc0cc0cc000038c9c60b8c80003fffffffffffff1818c791818e2d
  | 0, 9 => 0xff0ff0ff000003ff1fff3ff00003c0fc03c0fffc0fc1fe00fc1ffe0fffffff00fff0000000000000003fc3fc3fc3fffc000000000000003303303300300013008101300603ffffffffffc3c00000000000000fffffffffffffc0f006000f1c043fffffffffffff1818c001818e20
  | 0, 10 => 0xc03c03c031c17460030006003883ffc303fff8020fff8180ffff0100fc0fc0fcffefb8f9c7fb8f9ff783c03003c3802003c018003c7010f00f00f00ff003f01f803f01fe03fffffffffffff00000000007f800f00f00f0ff0f00f000000f1fe03c0fc0fc0fffdd00000000007f80
  | 0, 11 => 0xcc0cc0cce0e8b8c9c60b8c9c14bccfccfccc7c5d1818c791818e2d000fff000ffffc001fffc001ffffc0fc0fc0fffdd000000000000000fc0fc000000038f9c7f80000003ffffffffc705dffffffffff8e2df00f00300e3e03f01f803901c700000003fffffff0000000fffffff
  | 0, 12 => 0xffffff00000003ffffffc0000003c0c003c0c0000fc18000fc18000ccfccfccffcfffecff7efecff9fc000000000000000000000000000fff000fff000000f000000f00003fc3fc3fc3fffcffc7ffcffc7ffcfff000fff00003ffe0003ffe0000ff0ff0ff38fa2e7e7386e7e71d2
  | 0, 13 => 0x3fffffffffe01ffffffffffc0000fc07e00fc00000fffffffffffffc600300060038803f00003f00000e3e0000e3e0000ffffffc0300107ffffffc6060087fffffffffffff00000000007ffffffffffffffffc0c006000c1c0403f03f03f3ffbe00000000000000
  | 0, 14 => 0xc00c00c00e0b809c00b80801083c03c03c3fc3c03c01fc03c0000300300300ffe03901c803901ff00000000003ffff00000000007ffffffffffffffffc70038007003e83c0fc0c0000000fc1fe7900000000ff0ff0ffff0fc0fe07fc0fffe7c3c03c03c0003c03c01fc03c001c
  | 0, 15 => 0x1c07000001e00003830c30c30c300382e427202e4200420f00f00f0ffef38f1c7f38f1ff73ffcff3fff8fa2ffff386ffff1d2fccfccfccfff8bfc9fe0bfc9ffc80000000038380e007000e007040f00f00f00fff03f01f803f01ff83f3ff3ff3f83e3ff3ff83ff3f073
  | 1, 0 => 0xf00f00f0ff0f00f007f00f1fe73ffffffffc03e3fffff87fff80730ff0ff0ffe0efc00000000000003fffffffffffff1800c001800e20000fff000ffffc001fffc001ffff00f00f00c00001818c7918180000000000fcffef800000038f9ff7bfffffffffffff00000000000000
  | 1, 1 => 0xf00f00f00e0e03f01f803f01c1000000000000000e3e71fee3e7fdeffff0ffff00f0fffff80fffe018ccc0cc0cc00c0004c020404c0180c00c00c00fff03e01f003e01ff83c03c03c03ffc0fc07e00fc00000fff000fffe0e03fffc003fffc1003fc3fc3fc000003f81ff03f8000
  | 1, 2 => 0xf03f03f030010470638047060084330330333ffa2e327182e327fd20fc0fc0fce3e8b8f9c61b8f9c748003c0c003ffdd0007e790007fed0f00000f0ff0700f001e00f1fe333cf3cf3cffc7d1bd8dfd1bdffbdfffffffffffffc13008101300603fffffffffffff00000000000e00
  | 1, 3 => 0xff0ff0ff000fffffffffffe01ffc3fc3fc3c03c3fc3fe03fc38063ffffff000000000f007f0000000000c00c00c001d0018079001800df00f00f00ffffff01f803f01ffffc3fc3fc3c0000fc3fe03fc38000ffffffffffffff8c9c60b8c9c148330330333f3bee3271fae327e5e
  | 1, 4 => 0xf00f00f0ff0f00000000001fe0300300300070401800c001800e20f03f03f03fff07f07f807f07ff87fffffffffffff003800300380030f00f00f01c0700f007f00f038300003f0003ffbe00071fe0007fde00000000000003fffffffffe0003fffffcff38fa200000000000000
  | 1, 5 => 0xfffc03fff1c177ffe31e7ffe38b700c00300c000018180001818000ffffff00f0000fffffffc00e000cff0ff0ff3ffbe000000000000000fc0fc0fc000f80f807f80f8007bc03c00003ff80fc07e00e007fc0ccfccfccffcffc00000000000003ffffff00c705dfffffff1818e2d
  | 1, 6 => 0x300300300e3e03901c803901c700300300303fc3c03001f80307f9cffffffffffffffffff803fffff83ffffffc0c0041fffffff1c18021f00f00f00fff0060030006003883ffffffffffffffc07e00fc07fe0fffffffff00ffffffffffffe01ffffc3f3ffc0022fff8186fff8012
  | 1, 7 => 0xf330001f17400039f40003eb7fff003ffc7040fff8c00fff8e20000000ff0ffff00000003ff1fff03c03c0003fc1c03c01fc0007f8cf03f03f0300f07f07f807f060187ffffffc03ffc0ffffffffc07fe000c00c00c00e0b809c00b808010bff3ff3ff3ffe2ffe7f86ffe7ff2
  | 1, 8 => 0x1fffc001fffffffc0fffc0041fff8e01fff8021f00f00f00fff03801c003801ff00003fc0003fffc0007ffc0007ffcfffffffffffffc00000000fe007ffffffffffffff1818c011818021ffffffc0300003ffffffc60600000000000000000fc1fe79fc1ffed
  | 1, 9 => 0xf03f03f031f17470639e47063eb7003003000705c1800c781800e2cf0ff0ff0f1cf7ff0ff9eff0e39bf00f00f00c00411818c0118180210ff0ff0ffe0eff8ffc7ff8ffc17c330330330002203201820320012c03c030000000060631e40000003ffff33fffffe2fffff82ffffff2
  | 1, 10 => 0xfffc03fff00107ffe3007ffe0087fffffffff83a2fffffffffff052fffffffffffffc0f006100f1c643ffffffffc0000ffffffffff8000f00f00f00fff73f01f9e3f01ffb3c00003c03ff80fc07000fc07fc0f0ff0ff0f00f0ff0ff80ff0e018fffc003ffc0000ffffe03fff8063
  | 1, 11 => 0x39ffcfff9ffc77f00c00300c701c18180781818e0cfffffffffff0f3fffffffffffe73fffffc3c3fc3cfffffff03c7f9c00000000000003fffffff8c9c14bffc003ffffc00fff8000fffff800f00f00f0ffffc0f007f00f1fffffffffffffffff00000001cd8fad
  | 1, 12 => 0xfff00ffff0000fffe000fffe000fc0fc0fc0c7c5d1c18e791c18fad3ff3ff3ffe3eff9ffcfff9ffc77cff0ff00000000e7e73fe0000000000000fffffffc00000000f1fe700cc0cc0cc001d00d807d00d800dfffffff0f00f0c00000000000000000003fffffff0000000fc07fe0
  | 1, 13 => 0xfffffffffffffc0c006000c1fe403c00003c3fc0003c000003c7f800cc0cc0cce0e8b9f9ce1b9f9c74bc3fc3fc3c73df00000000000000000000f03fff740000003f07ffb40000000000000ffc7ffcffc7ffc0ff0ff0ff000fc0fe07fc0fe007c003ffc003ffff00001fc0007f9c
  | 1, 14 => 0xf00f00f0000c00e000c00e000c000003fffffff0000000fffffffffffff0cc0008bffffffc0c8004bfffffffffffff03201820320012fffffffffffffc0f806180f8004bfffffc0000000fffffff03f801ff00f00f00fff03f000003f01fe03fffffffff8fe3fffff87ffff1f3
  | 1, 15 => 0xffffff00000003ffffffff0e018cff0ff0ff3ffbee7e73fee7e7fde0f00f00f0e30800f006100f1c643c3fc3fc3fffc3fc3fe03fc3ffe3f00f00f0000f03f01f803f000183c03c03c03ffc0fc3fe03fc3ffe3ffffffffffff03ffffffffffff83fffffffffffff1800c001807fa0
  | 2, 0 => 0xffffff0fc0008bffffffc0f8004bc03c03c03ffc01800c001807fa0f03f03f031c17470639e470638b43f03f03f3fc3e03e01fe03e7f9e0fc0fc0fce3e8b8f9c61b8f9c74bffc333ffc0022fff8182fff80120000ff000000fc00007fc000007c3f03f03f383a2e3e7186e3e7052
  | 2, 1 => 0xc03c030001c07060631e400038303f03f03f0002203e018603e0012fffffffff001fc7fe3ffc7fe00fc3fc3fc3fc003f03f81ff03f801ff00f00f00fff03f01f800001fe03fffffffffffff1c18e011c180213fc0003fc000039f800039f800000000000000000ffffffffc07fe0
  | 2, 2 => 0xffffff0cce0e8bfffffff8c9c14b3ff3ff3fc707f1bf8dff1bf8e3f0030030030007400601e40060037fffffffffffffffff182ffff052fffffffffe3f8fffffe1ffffc7cfc0fc0fc0fffc1fc1fe01fc1ffe1c03c03c03ff17460631e4607feb40000000000000fb3fdfbfb3fe7f
  | 2, 3 => 0xc00c00c0fc0f00c007e00c1f873333333333f3e2fb27d82fb27e720f00f00001c0700f007f00003830000000000700000000000000e000ff0ff0ff000fc0f007f00f0007300f00f00c705d00000780000e0c0f00f00f0ff0f000001e0001fe303f03f03f3fc3e03e01fe03e7f9e
  | 2, 4 => 0xf00f00c0e00800f007f00c1c043ffc3c3ffffc3cfff81fcfffff9c0000003fce3e8800000039f9c74bfffffffffffffffffffffff8000000000f0f00f0c0000003f0e018c0000000000000e7e7386e7e71d2ffffffccffcffffffffffecff9ffff3ff3ff3fffeffe7ffeffe7ffe
  | 2, 5 => 0xffff03ffffff77ffff9e7fffffb4000003ccc7c5d00000001cd8fadffffffffffffffffe31e7ffe38b7ffffffffffffffb3fdfbfb3fe7fcc3cc3cc3fc1f46c637e46c7f8f7003003000705c1800c781800e2cfffffffffffffc0fe07fc0fe007fffffffc3c03c3ffffffffc38063
  | 2, 6 => 0xfffffffccfff8bffffffffc9ffcb00f00f00c705d1818c791818e2dffffffffffffff9f9ce1b9f9c74bfffffffc3fffcfffffffffc7ffc0c00c00c0ff0800c006000c1fe43f3ff3ff3fffffff3fffbff3ffff000f0f00000f0c001f80c000018c0000000000000fc3fe03fc38063
  | 2, 7 => 0xffffffffffffffffffffc0000003ffffffffffffffffffff03c7f9cffffffffffffffffffffff01ff833ff3ff3fffffffbffdfffbffffffc0fc0fc0fff83fc1fe03fc1ffc3ffffff0007040fffffff1800e20fffffffffffffc6f637f46f7fef43c03c03c3fc3c00000780000e0c
  | 2, 8 => 0xfffffffffffffff07f9e7f07ffb7c03c030007040fc07e001800e20fff0fcfffffefbfffc7fbfffff783c00003c0701c03c007803c0e0cc03c030001c07060631e40003833ffc3ffffc003ffff81fffff801fc00c00c00fcf03e01f003e01f983c00003c03fc00fc00000fc07f80
  | 2, 9 => 0xfffcf3fffff1f7ffe37f7ffffef7fffffc0038380fffffffe007040ffffffffffffffffffffc60638b7fffffcff38fa2fffffffe7e71d2f00c00f001c103f003003f003883fffffffffffffe3e71fee3e7fdefffffff03fff77ffffffff07ffb7ffffff3cffc7dfffffff1bdffbd
  | 2, 10 => 0xf00f0000ff0000f007f0001fe03c03c000038380fc07e00e007040fffffffffffffffc9fe0bfc9ffcbfffffc3fc003ffffffff03f801fffffff000ff003ffffffc001fe000000003fc003f000000003f801f0003fc000e3e88001ce18001c74b00f00f00ff3ddf81fc79f81fe6d
  | 2, 11 => 0x300300301f07003001f00303e30000000000000003f81ff03f801ff00f00000ff003f01f800001fe03ffc003ffc701cfff8078fff8e0cfffffffffffffff0ff80ff0e018fc03c03c007c401c00e001c00fa0fffff0fffffff3ffffff3ffffff3003003003fc401800c001807fa0
  | 2, 12 => 0xffffff0fcffefbfffffff8f9ff7b3c33c33c3fc7c1bc0dfc1bc7fbcffffffffffffffff1fff3ff1fff300f00f00c705d00000780000e0cfffccfffffcfffffff7efffff9ff00c00300c701c18180781818e0cffffffffffffffffe07f3ffffe73c03c03c03ffc0fc00000fc00000
  | 2, 13 => 0x3ffffffffffffffffffffe327052f00000f00e0e03f01c003f01c10300f00f00070401818c791800e20ffffff0c0e0083ffffffc0c1c043fcffcffcffffdffdfffdffdfffdffffff0001c073ffffffc0003833fffffffffffff00000780000e0c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 367 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 367 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 367 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 367 then wireAt i else 0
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
  | 6 => 32
  | 7 => 423
  | 8 => 458
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe1d470fddc406992d4ee1ac5d26ab654c3553cadc100452ebcee91cdaeb14fe2ab66ab8ba75f0115a38020d598eddbf992f28e1d83a923f98214dbe77cbf4130756cf26361330eb45ce1cbdb5bbd578d558f7d0e493385bc42bf325c37e1ea7f37ab9f7a33a3f5042922c94d1f37820c0fee17e80dd7e1fe04e5c737045ca6ac
  | 7, 0 => 0x2460eddc234f59c522ee679721af3d44218ad0ea213bbbe820d44a1520a3afea20827239206a9523202af70e200418631fa119121f83d1e61dd253aa1cf51ab41caf01861c2ddfdb1bf5e1041be5404a1a8af6b41a8a71791951bb941935201219011df918de981818734bb3185335d2175861371720c06616d9da46169b127513e77ce413a9910b137d159a134569fd122f385d120d0f3e11b81b06118dea88111b32130c51f0e90b5bcc600a6e173a0a15f3e7098bc15f092416bc0891d3ec08556bab084799070796f16d06fe7dbd05b2248e05adbcb60587632c04c274a20488472a04763c4a02dd727602d6b5970209315201d1c7ef01c0a2e700e34541
  | 7, 1 => 0x4ab9876f48eba98648a6f855487ee23d483e998a477ff63c4730400245ec0c4143258224427382b7421dfd1941ba6c9040f555e2406ff8b64062af313f710af23f6100963f34d8fe3e06d4c33dab0aa53da1925e3d6d90453c5a8742395d73d238eae610386169bc3812d84c37a50d97379768c2377d40033702fde2357fa902356cfdb33550415f34fd8f94347febe2341521d833a2557d331534613283629330c1874830be63352feb6eda2fa440a72f3605002e4b87842ddb2bc12d0125432bb7946e2ba14e5f2b30777a2ae907422a9d14172a622b562a2fc90329e3487529018c1128c747de28a985ec27eecaa2274327e326bde4b62604191424a1ae6b
  | 7, 2 => 0x709884206f58d3dd6e295eb96e1219f96def1a866af39715695fc0e76930dcae67dc0ae8677801c765a3f96a64e7d4c564b7501c64b21c3f640b0b2163e0daa363d7187c633afe7f6333ab206310ce0162fb6819629bae8561c56d4a61c4ca096145a55360d2ecde6075211c601628c45f57bf115e94aea15d2f97c55cd1d0635bdaa1345b5bdba75af39ac35acaf7bb5aa9b19959f643b959b50b9858a298575886daca57a8f66c5783654a577cac46566cd1dc55e5f96d5554c4da54ca25a454907275547ddd8e53a14bf652ffcd5b5205269551ff286251b27c0b508fbf734f794c924f3dc68f4f0792e54e4be9644e04f6154cafc42b4c30b8a94bd60637
  | 7, 3 => 0x9a552cae99a96ef698053683979656a297745e9e97332a1496c9b31d965daa8995100f3093b6f3a193952f3d938c4e4992bfb627913362cd9113a2ba90faa97290b2cc4c9079cfca9058e3418fef2ab18d44168d8cf3e6278ad0161b8abfe65b88fd9e588882b47387ef607b867edc2c85ad787d85325e86848f9194847892e484554d61835ceea68323c83582483f6781f6410c8159c9f0813065a6810e2bc380b0623380761e007f7740317ebd748f7ea086a07e0913087dd0fff87d6d98b07cfd474b7cdf22cd7c0430ef7b694c667b4e07a07a77b759783e0bd278273e6277a84a147787a42875ae762f744b2fc673f4cb467338033e7318b3507168e670
  | 7, 4 => 0xbb22517abb0557aaba9b00b4ba7e2584b98c4859b8466fe0b7df36a2b7ae08a2b710088cb69d1d95b681a046b6038571b5f12616b5c738d6b5a4d64fb4be817fb398956eb2de4f3db2c888ccb2a270e5b06d5a15b03607c1afbf570baf16551dae4c696cadc0bf04ad3ce00bad39f9b8acc76628ac9d4b7eac7561dfac5bd2c7ac2c6002ab43462daafa63baaaaa1b96aa1d5a1ca9de45e6a96481a6a8d2b317a8564541a7a34756a743bb96a73b2015a71bd314a668c145a610798ba5b70c88a579f612a454e127a44f2b4aa1bba7cca1a089eca181777aa0d8e4b1a01b6d6b9fe539c19f9ed0dc9f15fc5a9e5a14da9e237ed99cbc98229c8253ef9ba497f5
  | 7, 5 => 0xe0318a95e02ea024df8152ffdf2f56a6de6b731ade2a1898de2370f6dda7b50cdc9f5b07dc7c037ddbef145fdb78bcafdae8fa02da208f12d9ec8cf9d9c529f5d969bdaed92f797bd8c02ba6d72631afd6cb412ad633f60ad5669d3bd4a27a0dd44340ccd43ee6d4d411b917d39d0fdcd2fe84c0d130158dd02833baceaea6d4ce143b7dcdaa871bcd886acdcd679067cd3d5fe9cc473b60cbbbebbaca351ed0c952a32ec926dd4dc87414b8c861f688c8122f58c647bb61c639282cc55a2346c5321e52c4cb2b35c45af3f8c2931cfdc1609695c0d4ca20c07bc497c047c27ebf9f4a40bf96f89dbf2e94b3be749380be1b4ed0bd816734bc39ee4ebc2d3522
  | 7, 6 => 0xfe3e28e3fc5978d2fc3dc084faa06856fa61d661f9fe96e8f9d65510f9882daaf905cab7f880ee32f5337584f4bd585bf494a606f48dc47df264f621f1ef38d0f19545e5ee8ec002ee5d5774ee5c41c7ee587d50ee573222ee51aa60ecb0f16cec4e8ab8ebcdba36e9a1c8e8e85b1d81e7bf7392e5d3c32de560b635e4db44c0e48d0c5be485ba91e410b9f6e3d9d697e36cade1e1d6cc18e04c7110
  | 8, 0 => 0x227957f720e76f1520e0c9551fa119121f1de2f31d6cc1251cca14431ca04a7d1c4f9d401bfa5e071aea0a4d1a8a871e19d9378519cec22118391aa417beeb92179e92531795e897168f19c115c9f8f4155c76d3153db50e13e03d4013d5d67113753dcd13741cbf12afea6012859ef0120d0f3e1203cd3d11f56dd8118dea8811337061111b321310fb98ac0fccaf800f0eb80d0ebf39420e0815b50dd52f760c773f860c0d30c80bfe0a830b0609310ab35a530a944c7d0a7c280e0a79ceff09b19a3509362f25090539cd0833f08107c4f17b074f616d06f173f90542e9eb053879fc04d92638039fa6b50335e21d02aad2c501dbcf0801b074500028e6e6
  | 8, 1 => 0x41a5e61041579f7d4129e34b41270551404bf1993ff68f7c3f3c68383f2081f13ea9d6383e95daab3e8e344a3e70b6583dd5d1c13d4653de3cecc7523bef7fd43ab903833a5d6d8d39dce9fb394fb8b438b59803378e462f376d5ad836c21e2336b8da2f3674907336703f8936650291360b26313517af4534f24128343d60ba340a2dc33380ffa7326090e2321af59831e4c1ee31caa44b3157935130f8a76830be63352fa74d922efa42272eab1e602e8161812dc2dfc42d35ae4d2c54b4db2b61d0852a92cbe42a709c152a2fc9032a134ad929c14690299e18fb2946da2728c93b4a281f543527b71d742617efd52603f20d2406283b2337f35b22b25479
  | 8, 2 => 0x64fe0ced6452e4a963e0daa3636345cc632cf89862eab61a62e4a824623d59bb619d587e61437d3a5faa0f485ee1b02f5e46c38d5d220a4f5cf92bd15ccd19515b5775db5a659f515a2a1e4758d9d41757a264895783654a5709eed657071c3856cab36256bc14ea562090c755ca6f1f54faa4b65497707f53a138d5536d36bc5288adbf5259d3f651e8ca485169f3c250a5f51e4fb656414f0792e54d8b8bdc4d1f0d0a4c976bcf4b8bd0864b7de2204b68370a4a65c9ba493fdda948c49ed048812873479eb2bf475dbbe84732c7a146710d2045ec0c4145c7e5234518904744a1f9124464ac9d43dd747243007ac44273a13c426ce24241dca50e41bedf38
  | 8, 3 => 0x81825f1680f86743805cdfa17f4e6f717eb1fcf27d7af2fe7c5139427bf5a68f7be7163e7be224367ba151157b9511f57b7072c07a915ed17a7d51517a73dcc579eed83c78bbf1df789c2ad6781bbe887761408c76f5200b76ce8273769239d87656ba3b76104223758352767546e97a74c2d76b7432ac4a73f5bfea73d6544573c806ee7356fed3723112c2712eded370c409cc709f29e0709007b36ffb47d66ff842d26fdeeb236efb5b9c6ecbe70b6e9f6f316dc9ac696db13d6a6d7021b16be59fe46b6945db6ab6de6169dfb63469a020e96992b6f76990f250698745fb6905f1de68cac957687c392f670c27f96633c4bb661c891c65a9e554650d0185
  | 8, 4 => 0xa7b45779a7a34756a77df1eca7451c10a6c36e48a6132c8fa5979a20a390573ea31aba40a2856c09a1f93924a0580e3a9fa8003b9ea809f79e7fde839e6932b89e2ebeaa9d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9c702a6a9c2db8489af4a6149a74c3bf9953801d9856c76d983b62c4973ed5bb971576b395cf9faa95a5e40293ed392e93b4f31692e93b1e92b76c1d924c0e4492271bc392251e769079cfca904481bd8ffe28cd8ed83cbc8e6174548dbb17a38d7050208ca08ee28bfe1f158bf9ac1f8bd5dd3d8b313f378a80765f8a31c075890870db887fc317878bfb77873abcfc863dcb3485618e77848e733984515c6283f51b8582a84b27
  | 8, 5 => 0xcd3d5fe9cd087d4bcc72b8d1cbf8a2e1cbc2a3a1cb56f0a8cb4cccc0cb166e46caea6e3dcad798a1cacc134fc93813c2c8056c20c7b2b977c78ef939c74fc98cc749d4ecc647bb61c584359cc56e85b2c4fea445c397ce49c2f82f95c28895cfc25b793ec24a4dcbc23db30dc1c7c6d9c1a17268c1162fb5bf932072bf203be4be9151c1bd29a123bc61b383bbe65413baf6b536ba705dd3b94a71c2b8d96746b8c5c946b8a6039ab87c35b6b6c6f64cb54ee1f2b5416367b4be817fb3a73663b36f1e86b2f317fab1b9b89cb1835a13b12b8a76b0ba412eadb40031aba72f48ab623f55aaaa1b96aa83b7faaa179779a9950cc8a9167427a8d2b317a854886d
  | 8, 6 => 0xf98822def8213c27f7e6f7f4f6b1a46cf65a6128f589f083f4ea3e47f4062968f3f8611cf3f7ad9df3481209f2d2750bf2721ab8f1b3c92ff1585dc2f11ca230f0ca0198f09436ceefced22eef56e089ed85d66ced4cb68ced407379ec49cb77eb937f53e9b0e5b2e7919837e7484ecae682d354e548998ee4f1973be3e7eb29e3db6be9e1222899e052c65fe04b7191e02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35df632782dec9a6b6de2301cdddcd7784db78bcafda3bba91d8bf007fd8a178c2d85ec19bd843c6d2d70629ebd64c5e49d56e1b5dd54d50f2d4950c5cd3803890d292fa8ed170931fd12c9509cf2bfc21cee4c0d7cdfdc547cd75390e
  | 8, 7 => 0xfea82cddfdae81a5fbb7c077fbb07c3ffb4c7a98faf53e55fae06f9dfad91c3efa8ae9a3f9cf5244
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47dec9a6b6c2f82f95aa179779a31aba40904481bd7b9511f56992b6f7475dbbe83f2081f131caa44b227957f719d9378513753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8a218401084308022884100420c8201000000000000000310a8900c210c200c42a240314420800000000063151201c42a2403885448040000001431082008a210401144308021086100621512018a2104018c54480710a8900c2148201c62a240314430800000000063151201c62a24020000000f18a8900c654c201
  | 7, 0 => 0x140001081800000050000000400000000000000200000001000000000002840c00050800000210100218200000000140086080000121010001c20000000004000000280000001000000020000001400000008000e1010000000a0001840000000028000a101002a220200450400000708000006101
  | 7, 1 => 0x40000000000050818011410000190202000000100007080800000040021020000000008000908180000003000242000000000c0000001000061010000420000000004000908180040101000000020000001400000018000a1000001420000000014000000080000001000000020000000c000000280000005
  | 7, 2 => 0xc0064080800021000000000a0002840c0007080000000040001c2020004840000a8880800000020000c2000004840000000028000000500004200000000140000002000000000001c2060003840000000018000e103002182000043040c0009081b60952030002c2020001840c000308180000001
  | 7, 3 => 0x218206000084040000000e3151201000000000000001000000020000000000000002000000000001080800000030000000200000000000b08180000000002102000000000c0000002800000030002420000048400000000280012103000142000053040400000028010c100000000020015040c000000280000000
  | 7, 4 => 0x24200000384040086080000000030000000a00000000000108180151101000000060054440400000008000610100080202000484000000000000000030000000000000014008a08000000000000000000043040000000028010c1030000000a000084000000000000021000000000000018400000000180000000
  | 7, 5 => 0x80001840c0001080000000030000420600008404000000000151101000000080000001400070800000210000000006000384000000002800000000000000600000014000000280000005000000000032040400000008000610000000008000184000000001800000010002420200000000000508000002103
  | 7, 6 => 0x1c206005444040000002000c81010000000800038404008a080000021000000c2000001840c00050818000a103002a22020005840400840800000000500000002004204000000002800000050001c200000584000086081800000050019020200000008000508080000005000000040003840c000508000000001
  | 7, 7 => 0x2c200000000040000000800021010001c200000000000000000000000040000000a000000040003080000000020000000200000000000b0800000a103002a22020000000000000028000000000000000003204040000002800000030002c20600430400000508000000005000000020004840c000708000012103
  | 7, 8 => 0x210202005444040001081800000010000c2020042040c000000180000003000000040000000000000028000000400000002000000000000001800000042c02a406000284000000002000000030000000a0005840000000028000210000000000000000140020080800c81010021020600420400008408180000001
  | 7, 9 => 0x35040c00000028000a1000001420000430400000000280002103000000020000001400070800000000000024202000000140007080800000000000000a0000840c00000028000610000000000000284040000000000000000000c200000084000000000000161000021820000038400008608180012100
  | 7, 10 => 0x1c2060000840000000008000000400000002000584000000002800000010001420600000014000000180002103000142060000000c00010800000000300000006000000000007080000000030001c20600000014000308000006100000000060000000c0000000001081030000000a0001840f10a890080000000
  | 7, 11 => 0xc2000001840c00000020000000000000004000000040000002800000040001c200000484000009080800000010000c20600058400000b0800000a101000142000002840c000308000016103000000000002840400000008001610100000002000000040000000800000000000000000000004000508000108100
  | 7, 12 => 0x8000284040000000000401010000000200048400000b081800161000000420000000014000000000000003000042020003840c00000018015110100000002000284000000000000000000000000a00520404000b080000000040000000a0000000c00070818000e1000002c2060000001000a888080000004
  | 7, 13 => 0x40009080001081000002c20200000010000000000016100
  | 8, 0 => 0x60000000000000018000000500000000000000040000001800000010002c20000000014000b080800000000000000600000000000000000000000000000060000000c000000180000005000000020000001400000028000000300000008000000140000001800000010000000a00000000004a88180002100
  | 8, 1 => 0xc0000000800000030000000600000004000108080000000000000080000840000000018000000100000006000000000000002800121010000000200000014000708000000001000000020000000400000008000000000000002000584000003080000000000000000000028404000000280000001
  | 8, 2 => 0x200058400000708000002100000000000000000400000010000000000000006000000000000000800000000000c200000000040000002800161000000000200000000000000180000003000000000004840c00000000000000000000000000000000000000000000040002c2060002840c000000280000001
  | 8, 3 => 0x6000000000000001000000000000c2000000000c00000000000000100000002000000080000000800121010000000600000014000000280000001000000020000001000000008001210000014202000000000000002800000030000420600000004000b08080000004000000020000840c000000180000005
  | 8, 4 => 0x142000000000c00000000000000100004202000084000000000000000000001c2060000000000050800000e1030000000a0000000c0003081800000030001c2000001840c0000001800000010000000a000000000000000000000000000c200000000040000000000000010000420600000000000000180000000
  | 8, 5 => 0x5444040000000000000000000c20200000000000b08180006100000000060005840c0001080000000000002c2000005840400000020000e103000000000000000400000018000e103000000000000000400010818000000500000000000000040000001800000050000c20600000004000000000000000
  | 8, 6 => 0x1420000000000000308000000000000000000001840c000000000000003000242000000000c0001080800000030002c2060000000c00000008000e1030000000000028400000000180000005000000000000000400030818000a101000000060000000000a88808000e1010000000600038400000000200000004
  | 8, 7 => 0xc20200000000000000180000003000000080000001400010808000000300000000000584000000000000000030000000000000004000000180000000000000000000000c000000080000001000000060004840000640808000000500000002000384000000000800000010008020200000004000000280000001
  | 8, 8 => 0xa0000000c0000000800000050001c2020000000c00000008000e101000000000000000400a88808000610100000006000000140000001800000030000000000000000000b0800000000300000000000000040000000000000010000000a0002840000608818000e1010000420600000008000000280151101
  | 8, 9 => 0x2420600000000000000000000003000042020004840c000000200000005000000000000000000050818000a1030000000600000014000000080000000000000060000001000000028000000300000006000284000000000000000050001c2060000000c0000001800000010000000600000004000308180000003
  | 8, 10 => 0x60003840400070800000a1010001420000544404000308080000005000042060000000000000028000000300000000000000000000000000000030002420600000014000000080000003000000020005840c00050818001210000000008000000040000001800000000000000000000000000000180000001
  | 8, 11 => 0x200000014000000180000005000000000000000000030818000000500014200000000140000000800000010002420600000014000508180000003000000000000000c000a881800000030000c2020000000c000000000000003000000000002840c0000002800121000002420200000004000000080000001
  | 8, 12 => 0x1c20200544404000b080800021000000000200018404000908080000001000000000004840000000000000000300000000000000040005080800000000000000000000004000000000000003000000060000000c0000000800000010000000a000000040000000000000000001c2060000000c000000180002101
  | 8, 13 => 0x60000000000000018000e100000000000004840c000000000000005000000000000840c000000280006100000042000000000c000000180000005000000020000000000050818001210000000002000484040000002800000030000000a000000000005080800021000000000a00000004000b08180000001
  | 8, 14 => 0xb0808000e10000000000000000140000000800000000000000a00000014000000280006100
  | 9, 0 => 0x1800000030000000000000000000000000000000000000000000000400000018000000100000006000000040000000800000000000000600000004000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 626 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 626 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 533 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 533 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (4439481555160423051475630734196569975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 12]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96155__k11_aux

theorem PEqualNP.Outside.V_meta_96155__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555160423051475630734196569975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555160423051475630734196569975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96155__k11_aux.upper, PEqualNP.Outside.V_meta_96155__k11_aux.lower⟩
