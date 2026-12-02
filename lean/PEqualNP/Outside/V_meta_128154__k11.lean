import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128154__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xc5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0xcccc5555cccc5555cccc5555cccc5555cccc5555cccc5555cccc5555cccc5555
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xccffff00ccffff00ccffff00ccffff00ccffff00ccffff00ccffff00ccffff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xf5f5f5f505050505f5f5f5f505050505f5f5f5f505050505f5f5f5f505050505
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xffff555500005555ffff555500005555ffff555500005555ffff555500005555
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff0000ffff00ffffff0000ffff00ffffff0000ffff00ffffff0000ffff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x8dc58dc58dc58dc58dc58dc58dc58dc58dc58dc58dc58dc58dc58dc58dc58dc5
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xccccc5c5ccccc5c5ccccc5c5ccccc5c5ccccc5c5ccccc5c5ccccc5c5ccccc5c5
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcc0fcf00cc0fcf00cc0fcf00cc0fcf00cc0fcf00cc0fcf00cc0fcf00cc0fcf
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xf5f5f5f5c5c5c5c5f5f5f5f5c5c5c5c5f5f5f5f5c5c5c5c5f5f5f5f5c5c5c5c5
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5f505f50505050505f505f50505050505f505f50505050505f505f505050505
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfff0fff0fcf0fcf0fff0fff0fcf0fcf0fff0fff0fcf0fcf0fff0fff0fcf0fcf
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x88ccdd5588ccdd5588ccdd5588ccdd5588ccdd5588ccdd5588ccdd5588ccdd55
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffff5555cccc5555ffff5555cccc5555ffff5555cccc5555ffff5555cccc5555
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffff5f500000505fffff5f500000505fffff5f500000505fffff5f500000505
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff55550000555500ff55550000555500ff55550000555500ff555500005555
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffff00ccffff00ffffff00ccffff00ffffff00ccffff00ffffff00ccffff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff0fff00000f0f00ff0fff00000f0f00ff0fff00000f0f00ff0fff00000f0f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x88cc8dc588cc8dc588cc8dc588cc8dc588cc8dc588cc8dc588cc8dc588cc8dc5
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x8df58df58dc58dc58df58df58dc58dc58df58df58dc58dc58df58df58dc58dc5
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfffff5f5ccccc5c5fffff5f5ccccc5c5fffff5f5ccccc5c5fffff5f5ccccc5c5
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff05f50000050500ff05f50000050500ff05f50000050500ff05f500000505
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff0fff00cc0fcf00ff0fff00cc0fcf00ff0fff00cc0fcf00ff0fff00cc0fcf
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x88ffdd5588ccdd5588ffdd5588ccdd5588ffdd5588ccdd5588ffdd5588ccdd55
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x88ff8df588cc8dc588ff8df588cc8dc588ff8df588cc8dc588ff8df588cc8dc5
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (3, 2), (3, 7), (4, 6), (5, 7)]
def r1sG : List Nat := [1, 4, 3, 3, 4, 5]
def r2sG : List Nat := [0, 0, 2, 7, 6, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3232d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f28
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_14
def pairsG : List (Nat × Nat) := [(4, 0), (4, 6), (14, 6), (12, 8), (14, 10)]
def r1sG : List Nat := [4, 4, 14, 12, 14]
def r2sG : List Nat := [0, 6, 6, 8, 10]
def mpG : Nat := 0x1f
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x73f4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x60d6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

def isoMv_19 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_19 : Lower dom_19 roots_19 goal_19 4 :=
  lower_iso isoMv_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_26 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

def isoMv_37 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_37 : Lower dom_37 roots_37 goal_37 4 :=
  lower_iso isoMv_37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_44 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_44 : Lower dom_44 roots_44 goal_44 4 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

def isoMv_49 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_49 : Lower dom_49 roots_49 goal_49 4 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_56 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (3, 2), (3, 7), (3, 11), (4, 6), (5, 7), (14, 6), (9, 8), (12, 8), (9, 11), (14, 10), (13, 15), (14, 15)]
def r1sG : List Nat := [1, 4, 3, 3, 3, 4, 5, 14, 9, 12, 9, 14, 13, 14]
def r2sG : List Nat := [0, 0, 2, 7, 11, 6, 7, 6, 8, 8, 11, 10, 15, 15]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 18
  | 5 => 15
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772dbb8df94db2daeb8c7d0175bbc66d40ba204fc809f563fe19a070b5194c51dbf80d7527a7cf677277b9564e877b489956a58dc1559359c2e29bc830210027fd70ae8b166
  | 5, 0 => 0xfd8d7772f9ac9c1fdb2daeb8d5ebc1269a7ddb1072cf6ba861952de657e3d3b0366ccbf5365e6ce42515589322bb940816bd3049129291b907006be5
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcc0c0ff333333f0f0ccccaaaa00cc
  | 0, 1 => 0xffaac8c8ccc000ffcc0055550f0fff00
  | 0, 2 => 0xffccfff0fafaeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40829440dc141848c440da141ac2441052c41894c440489412c29440d4441896a428c41440949441cc1428c244188204
  | 4, 0, 1 => 0x40c2441acc14
  | 5, 0, 0 => 0x10309100312c280408294020625220620a55031182b340c415020620a20620916481882a888c41540e020a80620b11e81882a838c415
  | 6, 0, 0 => 0x40c414
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xebfa880ff8d763eb8a89c557401c
  | 0, 1 => 0xff7689ca20007fa202aa21477f80
  | 0, 2 => 0xfe73fe2ffffddd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3f30e8fc4c303c3a3cfcd1600ec
  | 0, 1 => 0xfd634f8f3e00eff040ba73c5ff10
  | 0, 2 => 0xfff3ff8d3e3cfc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf9c4dd13f9ac9c1ff320d3cad5ebc126d43eee95ca7ea1d2b38743085f3226f057e3d3b0563491321f3844161a03309d16bd3049
  | 5, 0 => 0xef2c2d88cb5d2961c43dd8e2402082922c89b5bf0fdaabe90c3cc1b2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x654
  | 5, 0 => 0x3a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_19

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 0, 4)] (by decide +kernel) (by decide +kernel) low_26

theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc, 4, 6)] (by decide +kernel) (by decide +kernel) low_37

namespace S_45
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (4, 36), (5, 37), (9, 8), (12, 8), (33, 32), (33, 37), (44, 36), (45, 37), (41, 40), (44, 40)]
def r1sG : List Nat := [1, 4, 4, 5, 9, 12, 33, 33, 44, 45, 41, 44]
def r2sG : List Nat := [0, 0, 36, 37, 8, 8, 32, 37, 36, 37, 40, 40]
def mpG : Nat := 0xfff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd61865c954469d1c
  | 4, 0 => 0xdb9a119a7fefc1c26d6501a22b4b1183
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000030300000303cc000000cc0323200003232c0c00000000330000003333c0c00000c0c222200002222
  | 0, 1 => 0x3333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x54332103
  | 4, 0, 0 => 0x75414510847506451304
  | 5, 0, 0 => 0x75104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc04d1f30fffb00f3fb2e6d9
  | 0, 1 => 0x3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfccc73c3038c38cc3338c288
  | 0, 1 => 0x33
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdad9bb2fa69388dd9cb7ad5d90d2d75080b37b3d3816cd20
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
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

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 4, 6)] (by decide +kernel) (by decide +kernel) low_44

def isoMv_27 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_27 : Lower dom_27 roots_27 goal_27 7 :=
  lower_iso isoMv_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_51 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

def isoMv_53 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_57 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

def isoMv_58 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

def isoMv_60 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (16, 0), (3, 2), (3, 7), (3, 11), (3, 19), (4, 6), (5, 7), (14, 6), (9, 8), (12, 8), (24, 8), (9, 11), (14, 10), (26, 10), (13, 15), (14, 15), (16, 18), (17, 19), (26, 18), (20, 22), (21, 23), (30, 22), (25, 27), (26, 27), (29, 31), (30, 31)]
def r1sG : List Nat := [1, 4, 16, 3, 3, 3, 3, 4, 5, 14, 9, 12, 24, 9, 14, 26, 13, 14, 16, 17, 26, 20, 21, 30, 25, 26, 29, 30]
def r2sG : List Nat := [0, 0, 0, 2, 7, 11, 19, 6, 7, 6, 8, 8, 8, 11, 10, 10, 15, 15, 18, 19, 18, 22, 23, 22, 27, 27, 31, 31]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 7
  | 4 => 138
  | 5 => 207
  | 6 => 86
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9f9ce9048aacfab782a124017f753bad6ffaf20c40d95b8d336802de
  | 4, 0 => 0x78f2b43277d20ed57769927973f97bda7332cf517267bd946bc696946a48e95e6924411568f2a3c966f130a065b6265b63ec75bd62766c6a60e45a0d5f7f333a5dee53b35b992363567b1d0e554b2ca84eaf2cca4ea162b94b19d477464808294036a5493e56bda53d48a42d3cf28de73b28be1136bdad8f31808b13314eb7ba30e63b5e2fab06002eabe05328f389c327af0656209411fa1f9b8ecc1f8d7cd21de2ca101d7fd8691d7442d61d6e35d3165647ca15eca9f214ed60a114c4887a142ff81113340a75121ad29f10d99a970f6fc4720d463b190be73b050b2beef10b0d4e8709f969b008ff51d308fe95f807645c1205203c4800f7364f00f5fa14
  | 4, 1 => 0xe669e8a7e5abd4abe50b47efe3c9b1a3e37127e1e322f955e1ac9a5ae0bbfd0edeae005ad9255a05d90cd993d24a4143d19c2b14d15e939bd0804888cf3703a1cd5541cec8ec6d57c8e6b3a9c54d264ac41aa109c31fcd51c2b00334bd562531bb4eb3e8b9da4554b5d948d8b37c1edab34366caafdb9335af9a72beaed16c70ad8c760aab3e6888a7dc42a6a6028a55a5f2f963a1bcc7a7a0112d7e9e17522a9cedd0c69c8e6a129b0c0f439a1079fd9815dcc49812baf096fc7685963e8f74923f25ce9082cbe78fb4853a8b7b3c4c8b18d3f98994fb608843783383784d4983276cd483250cbf7f851b437ec9cf2f7e19efc47da823697c9c76367ba01879
  | 4, 2 => 0xffc4b10efec9dd56fc48ec3ef68d7c06f53c2b59f1a3f134ef65b875e927aee5e8109ae9e6838ab7
  | 5, 0 => 0x42aea8fc4178a70a40f5e440408150033fa5868c3b1af40039434cfd37d7a2aa34dbb5ef34686c9b341e8c8e32d1f4d831eb7c192ea842142e3f09212d0c83e02c11b0282b33796e29c23574294ff08827c4db6e27aba983277d099424aae32c240a507f2386361322d7cb3e21dcf786202b3c421fde803e1f79e9241b368a631a8db91f19cdfe6c19a09636177af3bb16e8cdb9166c1ce216244b0815c1f4c61542072913340a7513339e7a116e796a1101d1c10daee5ac0d843e680c3ac9150c2bc12d0ba1feb40b30f0c20b2beef10aac32c20a171b2209f969b0091860b208fe95f808beeedb089402ac07edb6bd020b4d4301ebee970122e84900f11e2c
  | 5, 1 => 0x970c960a957ad7c4936d0a228d6a421b8d5e57e28c26d0d08b2217d889cf211d86d08477853b919d849f4d6f83276cd4831e854c819e4b1b81280d2281016de37f7592d77f3fdef27eea64487d31730d7c9c76367c1562fd7648b26476170e1c7589cea770ba85647085c5f46fd154426e2ceea76cb27ecb69465da4673edc7a6622f38765fd403f656c45796452d33c630d066960fb6b5a5fc9cc645e0538db5de4c2185c3510715a6d81cb58cd33d357771f1b56f1a791554e8d195511951254c2c1e55493a5435461d1ea53fc340f53f9558e52162ce751b447dd513690ca507cc0cb5003adda4e710dd84ac2208648def7df478b79744774754743a72c2a
  | 5, 2 => 0xee585ed4ed5d8b1cebff8787ebf9cdd9ebe152fcea67589de9449926e7dc260ee4945e1fe3d8344be0122938dead945fddccb825dc9ae8ebd9ffb797d8f590d2d68f390ad5768898d39bb892d22a7294cfa0f3edce24c80bcdf323c3cc98c50bcbbee8b8cb045f50caef5cd6c9061393c8969b0bc81e5693c78addd3c48e9472be1f2973bdb0d77cbd485b20bccc097fbc9a6537bb441fa2bb04d9fab73ddc7fb5c0d7bfb335d5e6b30ae662b2499772b23b057bb027b205aec3fd1cae8e567cabf49b79abef9c94a879b6c8a6c322b4a4681933a1dce95fa1a75044a158cef3a0f0d8e69faf90669dbad7309d033dbb9cd199739aa18a8c9822ec0c977510bb
  | 5, 3 => 0xffddf1e3fdfd835afb289237f8761984f844753cf6a3511ef65b7f44f62b2689f471adcbf3c8cab8f2851349f262a957f00641f5ef8ae415eedfe5eb
  | 6, 0 => 0xaf39eb00abdc08e6a84eabcda7b2679fa43b2752a252f9229faf9066992a284c989ce8d797931084965b8972944fd67f93cd9f949398e0248d533dee8c5977d4887f5fa98765ed6c840e858a82dce69480f7dc487f482aa17d809bfb7aba7e967a04c1c179238a6e7861a749770f4e3f752947176fa0fe1b6bf2120f648bc13a5e2e0e305c56672d5c4ae5895c0313af55e50f0851bb5c444ad7f59e47bdfd5c428d03543e9d253d3e49a49339fbe7e93414ebf12eb518e42e3f09212dbaeeb52d0c83e02c11b0282b00d0ed251e67731e3bac671b578f6c19b66b4e13195c25129dfe45119db15f116b79041070a54c0325436802aad22602792dde00dfd255
  | 6, 1 => 0xffae031bfd1ca526f9149e8df6aed2c2f53d8cc4f1ce653bf1063df3eba9b53bea46e1dae6cfa18de0c3f1ace05b7550de17f42ad8d3f1efd55cb1a2d33acc35cf07b5a9c77d13c2c4ba6a74bfe4b3a3ba882aebb6245536
  | 7, 0 => 0xfc031dddea902df2ceef2316b96ea3a2b762f0af9dcd98c692b4184b7f5dffb934b0cb8f258c480e202fbf5614e17f6b0d59fc0a09e2bbbd
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaa5a533333c3cccccc3c3ff00ff0099999999fffff0f0cc33cc33aaaaaaaa
  | 0, 1 => 0xccccc0c05555555500cc00ccccccc8c8cc00c800aa55aa55ff00f00fcccccccc
  | 0, 2 => 0xff00fa00bbbbbabacc00cc0033333333ff33ff33fffffcf0fffffcfcff00fc00
  | 0, 3 => 0xccccc8c0ffccf0c0ddccddcc88888a8a00ff00fc3333323233ff33ff00000f0f
  | 0, 4 => 0xff00ff00ee00eeee00ee00ccccccc033333737eeeeeeee88888888fffffaf0
  | 0, 5 => 0xeeeeeaeafffffff0ff00f000bbbbbbbb22222222ffaaffaaaa00aa00cc88cc80
  | 0, 6 => 0xff22ff22ff33ff30ffff0000f0f0f0f0ccccccc8fffffafaaaaaa0a03333333f
  | 0, 7 => 0x11111111eeaaeca0fffff3f333333030ffccffcc00000505cccccfcfaaffaafa
  | 0, 8 => 0x303ff00ff0500330033fffff2f200ff00fa33333f3fffaaf0a033333330
  | 0, 9 => 0xffaafaaa33003300ffccffc0aaaaafaf00000a0affaaffa00055005faa00af0f
  | 0, 10 => 0xfff00ff03fffff8f8cc00cf00ff11ff11cccccccfaa00aa0a00000c0c
  | 0, 11 => 0xfffffffa00ff00f044444444cccccdcdff00ff0f00000f000000050f00550055
  | 0, 12 => 0xffccfccceecceeccffffaa0000aa00aa55005500eeaaeeaaffeeffeef2f2f2f2
  | 0, 13 => 0xfaf0faf055555050cc88cc88fffffefeff88ff88eeeeececfffffffceeeee0e0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21028c488006104073080031840a00c104066080803
  | 4, 0, 0 => 0x820e18404106004042001b4041001a41000c984045c40e404104164042000d4221078e404540144041060e4044c40042410780422407804042070d404305804
  | 4, 0, 1 => 0x438a27454214984045c60040421400404890a7404200264040108d40838a18404892a140490a80404100234044c0214088909844010f8040478a8040410e8e4
  | 4, 0, 2 => 0x4dc014404d840046ad00804041198045cb5200404900274042071941054718464118944041003040890018404117a145cb401442600a184041162b404940144
  | 4, 0, 3 => 0x41120e44a2001841039398404110bf404f84004044c71447a1003c47654018408218ba4725401846420ab14043c01946a11a0340421c2741e54018404400144
  | 4, 0, 4 => 0x8200484083c04740518400404540454045c014404a92004881001440420043404112004045404240410b1440400a0d464107a145d044004044c014404100404
  | 4, 0, 5 => 0x430a8045d3c4004044c04e42020018404eca8e4243ca8040534a804082264b405280144043ca8e4044ca80404200494045403c464218a740410438464112004
  | 4, 0, 6 => 0x83001840400c944054c4004100069842a00a184262001846ad040a45cb440e404129004643ca80408228984049440e44010014408e40504223ca80404e4a804
  | 4, 0, 7 => 0x820059404214d845a200574641063149420018405584004044040e4223c027404300274aa107804115001840410f8042e200184044c02b404b5200404d80144
  | 4, 0, 8 => 0x4547144044c40e4044078040488aa1400513984221004240412e00404a94944645c4314b62005a4
  | 5, 0, 0 => 0x641040f00a08208580159020800a280042000d4640820852a084004e6140022a00a22e04a840050008988008d5a085361410410023a820800714504104007ea442081e0141047220029104100145
  | 5, 0, 1 => 0xbe0820800a481082a015ab444550a80045c400404ec20042a104002861420800c4c2ae64104005004420f00800104180101041002f2829e104005041040ebaa0a504100141041e010ab554d14945
  | 5, 0, 2 => 0x6a4da0800ad4260005140040050c2000528400404200144ea441082a01410800c53a820800a2b56ad040e1aa0822d10395ab42a38a2b526d040e50410400aea082080141410400513a82082005d5
  | 5, 0, 3 => 0x6ad00211aa082081d8d5ab444950ab526d00215008020800800100289d0104c42002b508d0e8e50820a8030a082081c6141041001d282c2104005640841500a0841500395ab410006ab568540145
  | 5, 0, 4 => 0x82260030ad423458ad5ab44a00a28210013e456ad07144ea082081c5159041000c2d5041040050020a80308b812d100142080038c2b568890a75041110842b6c208006148841000c2b568200265
  | 5, 0, 5 => 0x7a0820028a104004e6140020838a2020998400564084004ea089840051410800393a820800a3c5041110028a001044485012a0800a29104200275ca11a0028a08208016140021000ca3204104315
  | 5, 0, 6 => 0x240820800a0822c005141670820029104404005000898028810400316957020800a282761001450009508528082004251410410547282082120056ad040e32a0820f005141131000a2823c104005
  | 5, 0, 7 => 0x6a11a217ead49b41c5141081e540282b610400564082081ca001082a3901041e5402ae04112005041340800a0820052514122105402800411200422082081ca004004e61012a105402b56ed00145
  | 5, 0, 8 => 0x48928800a002081c610104d4200280043ca804088840030ad5a002835410410393a8208b40145541040030ad49b400514882083c02ae0420a80504ec41500a08208980174820820028210540215
  | 5, 0, 9 => 0x6a4da1500a001251001000210393a2e08200185761040030a11c8800614108009c6a841001098504884004ea1040f006159022e20028254200275041001430a0013b2a011902083002b568540455
  | 5, 0, 10 => 0x6ad12881ca082080109416210540282d6104005041003128ab8108009d413b10013a8064104314082002930a0822f10015a93680272b576d0a8e504200214ea801041001402e5a200202103c0275
  | 5, 0, 11 => 0x410a8028a0898410015ab40064a2b5a6d0400500088080080820800f17602082002845a200185082001896a0a084100141044420728210013de504104008aa09504103942080062828210540185
  | 5, 0, 12 => 0x820818014104100372820800a4e55c082081ca09d84103941082a00a28210540315640820842ad49b400ad4104103b72bd04104005053420800a08208da01410410006a82082078e5
  | 6, 0, 0 => 0xd5a150051403526d040056a11a001c519a84682003f66a11a0029399abb08d040e66ad041500519a84682368066a11a0800358002082002956a11a1500519a9308d040066a11a221039802e041040050009d8410015a8468200456
  | 6, 0, 1 => 0xd5a00289d5a8469884006000820800514002082003156b8423410019ab4105400e66ad0400289d9a846800a2b66a11a00289d8002082001856a11a0801759abb08d002166a11a081d759a846821600600d5a080035400208b44005
  | 6, 0, 2 => 0xd42341c515a84699840066a4c23400519ab4100072766a11a220051803508d112156aa8234005180020820a8056a11a080161803509bc400500d5a0800655ab410013e466a11a081c518000041001446a11a2210859a8468207636
  | 6, 0, 3 => 0xd5a082a394002082002756a11a0052519ab44420a8066aa9a082a019a8468b0014600d49b400515abb08d0014600d553410a540320410400500001082a010002082000e56a11a0042519a846820a8e6004410410015a9368200146
  | 6, 0, 4 => 0x6aeda08009d9ab410010a760008222100140025410400500d5a2510014035682072756ad04004e359ab4442002766aa9a08009d803576d0a8056ad112510018000042002746a11a081c9d9abb6820a8066ad04150085800008200184
  | 6, 0, 5 => 0x6aa8234103980020820021500082081e015ab4c420a8066bac23410018000041040e4
  | 7, 0, 0 => 0x10410010035682002756a11a08009d80356820a8056a11a0800399a846820a80600d423400515a84682001466a11a0800a59abb08d040066a11a080085803508d040e56a11a2210019aaa08d04006
  | 8, 0, 0 => 0x3508d04005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x549010056d19fea92e601f93fe0002418fefffdb86afec3875492579
  | 0, 1 => 0xa92c200ab6da860000078a92c278a92c2005252486f93da79a92c278
  | 0, 2 => 0xf93fe0056d3dffa92c20056d3d87fffff87fffdb86fffdbfef93da00
  | 0, 3 => 0xa92c200f93da00a92da78000247906c01fe56d3d8756d3dff0002479
  | 0, 4 => 0x6c01ff0480179f93e600a92c20056d3d87fdbe7790000078fffff86
  | 0, 5 => 0xfdbe779fffff86f93da0056d3dff5492501fdbff795012400a92c200
  | 0, 6 => 0xfdbff01fffff86ffc9004ce34b82a92c278fffffff549010056d3dff
  | 0, 7 => 0x241886fdbc300fffff8756d1986f93fe780000000a92e67956d25ff
  | 0, 8 => 0x2401f93fe0006c0187fffff8706c01ff56d3dfffdbdb0056d3d86
  | 0, 9 => 0xfdbff795013c00f93fe0054925790002479fdbff0002400ff5012479
  | 0, 10 => 0x79f93fe01fffdbfea92e600fb7fe86a92c27950124790000078
  | 0, 11 => 0xfffffff06c0186a92c200a92c278f93fe79000240000000790240086
  | 0, 12 => 0xf93da78f93e678ffdb4040480179a92da00fdbe779fdbff79deb6f83
  | 0, 13 => 0xde36f82ab6da86a92c278ffffffff93fe78fdbc378ffffffefdbc300
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4bdd5f000e028fff1fd7f03fc20f4b3d77fff03d0f03e027f4b2170
  | 0, 1 => 0xfff03d00b4de8f0fc03d8fff23f0f032020fb722aff03000ffffe3f8
  | 0, 2 => 0xf032020f4b2170f03e0200001c07f03fc27fffe3f0fffe3f8f03e020
  | 0, 3 => 0xfff23f0fff03d0ffffff8f4b21700fc03d800000000fc1fdf000fc2f
  | 0, 4 => 0xfc03df0fc03d8f03e020fffe3f0000dc0ffffe3f8f4b2170fff23f0
  | 0, 5 => 0xfff23f0ffffff0f030000f4b3d770000000f4bfd70f032020f4be170
  | 0, 6 => 0xf03fc20f03fc20ffc0040ce30390fffe3f0fff23f0f4b01500001c0f
  | 0, 7 => 0x1c07f4be170fff1fd70000000ffffff8000dc0fffffffffff23f0
  | 0, 8 => 0x1c07f03fc2f0000007fff03d00fc03d0000fc2ff4b01500001c00
  | 0, 9 => 0xf4b21700001c00ffffff0f4bfd7f0002020f4bfd700b4028ff03fc2f
  | 0, 10 => 0xff03fc27fff23f0f03fc20f03fc27fffe3fff032020000e028
  | 0, 11 => 0xffffff00fc03d00b4c288ffffffff03fc2f000fc20000dc0f0b4028f
  | 0, 12 => 0xfffe3f8fffe3f8fff20600480150000dc00f4be170ffffff8ce30390
  | 0, 13 => 0xfe323b00b40280f4be170fffe3f8f4bfd70fffe3f8ffffff8fff03d0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 112 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 112 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 112 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 112 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 57
  | 5 => 113
  | 6 => 125
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbb8117ff9e597b6f501f7abf1ce653bebe152fce9c50d7ce6c120b4e074e09cd9fdf221c7fd7a17c77d13c2bdb0d77cb92c3756b6245536b459ecb8a7b058a4a031ee1aa028a6849d39683c965b897295a9d7fd8cfe624088426ee68421a59883799cbd6fa0fe1b6f1ab5ac693be28665d86cf361cf238b5c2c6be35b1d5c6a5a0ec0b857a6687b5609e07f554e8d1953964cb350e736a24613151844559e843fa5868c3c6713283a2f8ce9392a54d0358f08773570cdea2fffdc592c98e86f294ff08825ea93131f1b37e61eeba23a1b0ba4e9177af3bb120157630b1f7c710283d7db
  | 5, 0 => 0x70b2e9776f1a364f6eeed1cc6ea210096c8c180f6c239bb368c4bac668b3e8bd67923585669761cd639d28a15f02f2985ef68d135d5fefa75d20b7ac5c4ae5895c3d6f0059e8c3cb58a222a755401a0e52ebff0a51ce5b0d4bad5fac48fdad434634747b449d8053443f929643c43b5c3e9d253d3c5630303c2cdf5c3b9f0b583b02116339ad823d37cb9da43514719334b537fc2f171e862da2906d2b77b6c92a7326c624650f3a2394dd1a1f16380d1d85073f1b49a3511ae126f5180b3feb17acbd8a14e17f6b144dd2371447860c137bf60313101ed10e2932040dc07dda0d674edf0b10510409d43ae407dc98950768f8bd06aa135405af3f9c0429cdac
  | 5, 1 => 0xfeb681b5fc031dddfbd9e8dff934e49af2e7ec84eb109447ea902df2e0c3f1acde8a14b6dd17a744d53e3788d405edd2d101dc4fd0404820cefcb26dc8135a4ac38e38dfc1f42ba4c04c826cbded48afb96ea3a2b959803db10d02eeabf61cf4abe9d2f7abdc08e6a532e091a20fcca0a1469fc398b3bfd5966382919486a729944fd67f92b4184b922dcfdc8ed848c18c4efcb6894fe65a88823e2a87a8b569878ab1f984e23dbb84a3901f846c464f7f9118fa7f3f86137ab982ab7861a74976a966e3
  | 6, 0 => 0x53e6ec1b53b9c923522a38b64f6731104e744b384c6898454c67d2ee4c17dab44bb75dea4975830c47dfadaf4536ca054523fb8544686d62432b1712431deb0141e773a93b1e5a1b39f726de377f2b043623390134868e87340a509432d3405c31a1e55230b117c62e0794482d2c60c42ca7a2c42c56ab272a7c12ed2a2db61c29d57b052995bf2927b9bfe12515df97221681752200a8ef21c99be521c6893b205f4d0c1f16380d1e7c3eae1e69702e1b2ce8521949af151826968b1773a96916dcec8a162a946a15fb06b4151f25271463a74f13f52d3d0f7afd400e4e5b030b26261c0ae759fb0974d4bb090f6918042f0bce03732ac5019d2ee6002ac174
  | 6, 1 => 0xf85151b8f7190802f414f67ff0a4feebe6a1530fdc6c9a6dd8344ba8d4201d1ecf093724ceef2316caea9644c9ea7394c522e6d0c459b9f3b799c159b762f0afb1546e71ade2fa2fabf7e5b9ab95585aaabbcf99aa9dcc29a0a9a5cea096d74e9ff48b659f5f58909d5a4f729922226d95aae2208f5b40ab8ebe1df08d14c11b8ce78f5386b042d18508766b8033d1dc7f5dffb97cfbddfb7cc16fdf778f0ba976585455764585d575ff193a75d434127308fdf970300e636f367d346ec079dc6d5a53076ad94e7569478eab62c36fa26029e0ea6011f9b35eb225885e39b65b5cc09c6d5b4f406c5ab749795ab570fb5606e488
  | 7, 0 => 0xe269044aaade5e70a78f0814974979bd599be9b2569c8b90564c93562c35619121a8620b1f16380d1e29e5df090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1b40412050203881714c420500018410000e104d12008131002205060288134406205c1300814000000490104810080a2040201881400000039130081614842044110081400000015002881210062049101881048c420502038810280e20484038810180e2040000000800c51010000000000c9103
  | 1 => 0x21441000411050010441000401040031441400c01050000001400c4105001004140084104000384140002105002044100080104003044140006105000284100002104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100002040043001042042003080080081003082040000000
  | 4, 1 => 0x30821c00420400060021830c1000141002041
  | 5, 0 => 0x6005d05805560d50144534820923514003ce20d30b08a248
  | 5, 1 => 0x231f79d2c028901c00c09b30040208204c010603699000
  | 5, 2 => 0x5000a0830008420425c30205d009008308140208c41040c
  | 5, 3 => 0x2501002417400002003043002
  | 6, 0 => 0xaaa8a18603215148a26dba60a203278a696489b8548e2410
  | 6, 1 => 0xab0420aa6820ae2beaaa5994a0ca9b414baaa2d522b2b32a
  | 6, 2 => 0x84c81b42731b4289a79cc921aa442685086bc50a109e7b9b
  | 6, 3 => 0xc40ca0c3203108546d031082d86930c4269a2860c23
  | 7, 0 => 0x52b514514514514ad4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 6 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 138 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 138 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 207 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 207 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 86 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 86 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (3, 2), (3, 7), (3, 11), (4, 6), (4, 36), (5, 7), (5, 37), (14, 6), (9, 8), (12, 8), (9, 11), (14, 10), (13, 15), (14, 15), (33, 32), (33, 37), (35, 34), (35, 39), (35, 43), (44, 36), (45, 37), (46, 38), (41, 40), (44, 40), (41, 43), (46, 42), (45, 47), (46, 47)]
def r1sG : List Nat := [1, 4, 3, 3, 3, 4, 4, 5, 5, 14, 9, 12, 9, 14, 13, 14, 33, 33, 35, 35, 35, 44, 45, 46, 41, 44, 41, 46, 45, 46]
def r2sG : List Nat := [0, 0, 2, 7, 11, 6, 36, 7, 37, 6, 8, 8, 11, 10, 15, 15, 32, 37, 34, 39, 43, 36, 37, 38, 40, 40, 43, 42, 47, 47]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 9
  | 5 => 97
  | 6 => 115
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc49f1a8c4af9233b06a0a498de18fa37aa28035696566304a85cdb243d47da53e463830
  | 5, 0 => 0xae9afd55a9415110a78c522fa24a854da1279e779136cd7f8fe4b7e28ef3028e8e0da50a8a92b5e18a74e2967f52d11a7e2157027bf779f57a2af5e079951cf17880c44a77ccfac574682a5970e557e66d45504e6c6afc2e638b5636611226aa5baf471c5b27b0ba5916b5524e445a544cd5a8d34bfc22cd4a24966347ed608b46443aa94223535d3e56338c3ba04c2738312f9e37ccbc333764ef8c359cf99e34895f30341cc59630b3997030677d622e270eb32a1166e824e9b6a224e1448c1c4fab591b92d3a41a720e0c177657c416c3b206163312ce1426294913ee7a04118dabdf112f477a111f5dfb0c678d7c07d29db5078830fc06f6f792038961d7
  | 5, 1 => 0xffd7ecf4fd827e1dfb8d4e71fad4ca55fa771c47f84b3ceaf44de0cdedd570abed892e61eab6e3a6e8bd0804e4c4d114e0401c2fe00f53a0dd5826b9d98186fad95518bad8f63781d58dc6b9d24569e3ccbb5f47c4d157c7c355f32dc191820fbe108a12bcf9dc1eb9f448fab51efc35b1ef0574b1803c73b1277d5fb06a0a49b0631f81
  | 6, 0 => 0x897f3b7488a6b89786e30040840be4687fec20777f1f75fe7dd631057db4ea9f7ac87f6278fd1a20759fbe6d7533efca741dbda073d2db8873774c1c71f6c4627167d63b6f4ee3266e9aaffb6dfce96c6ccdcd166a6fe8176743c27a643bcb12626ee82d60e36d716068775b604338f95f507eba5ec16862573077e952708fe2515a5db85014fdb04f36a8fa4dccdb544c7768a749edb35d4617139e3d9a27c93b28c1d23adc66a73950ebeb3752c90a35ad773a3321440532320ccf315a125c2f9f757d2ba0e59d2a156ae123f7e924228b45be1e84921817fe13601720d1bf15d6ddb414bc681a141d80240f49110e0dbd2b1b09c790d60641460f0352024a
  | 6, 1 => 0xff4a4d8cfe6d716efd31b98dfa8c0fccf3adac55f389fb4ded0bdcb1ec8120f5eba23452e62aa995e4628769e35d8355e34654cedc5b3683d8fe9e6cd8bda17ad70574bbd6ef288bd628af5ad3843bbcd08351f3cfc0bdb8cf73437fcd6708c2c8a5e75ac5ac41f6c4d7d10ac275257cc1b7511fbd1a7810b9c6c625b7e37ecfb4931f91ae962dd4ae73dcb9aa2fb46da892be35a835d8cba7a8cba9a3e855aea2328642a063b8f798fa57c198f2bb2896a6f38c958f6af2928d035a9176d1309001bed48cca839989bd03a7
  | 7, 0 => 0xe2354b11ddfd62dfdb303c9fd0d157b6cec1e1d5cb56f506bcaa8a54a7be4e769836724196aaf7858151f4be7bde9db267219c704384b52f3c08d0230bf0396e058fe465058847cc
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff30ff000000ff33aaaa0000aaaa0f0f00000f0fffff00000000f0f00000f0f0cccc0000ccccaa550000aa55
  | 0, 1 => 0xff050000ff05ffff0000cccc00ff000000ffff000000ff00a5a50000a5a500ff000000cc555500005555f00f0000f00f
  | 0, 2 => 0x50f0000050faf0f0000af0fddcc0000ddccff000000cc00ffaa0000ffaaaa000000aa00ffff00000f0f000000003333
  | 0, 3 => 0x3030ffff0000ffccf0000000f000000f0000000fffff0000ff00333300003333ffff000005050000000000ff
  | 0, 4 => 0xfc000000fc008a8a00008a8aaafa0000aafafff00000ffc0ffff0000ff0fffff0000aa00f0f00000f000f0f00000c0c0
  | 0, 5 => 0x50500000505fff00000fff0ffff0000fcfcffff0000cfcfffff00005500fafa0000fafaa0a00000a0a0333000003330
  | 0, 6 => 0xfa000000fafff00000ccc00000000000f0ffff00000a0acccf0000cccfff030000ff03005500000055fa000000fa00
  | 0, 7 => 0xc8c80000c8c8ffff00000303ffff0000000f00fc000000fcffff0000f000cdcd0000cdcdffff00000f00ccc00000ccc0
  | 0, 8 => 0xfafa0000c8c8f0f00000f0c0ff0f0000ff0f0f0000000f00000000000033fcfc0000fcccaa0a0000aa0a323200003232
  | 0, 9 => 0xfcfc0000fcfc00f0000000f0eeee0000eeeeffcc0000ffccfefe0000fefeafaf0000afaf0a0a00000a0a0f0f00003f3f
  | 0, 10 => 0xfaf00000faf0550000005500ffa00000ffa0fffa0000fffaffff0000eeeecfcf0000cfcffaaa0000faaafffc0000fffc
  | 0, 11 => 0xffff0000fff0f0a00000f0a0ffee0000ffee00aa000000aa505000005050ffff0000ffaa030300000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x63008b4040448a40c080854021420a40c080894062008540e0808540c04284406080804
  | 5, 0, 0 => 0x18080853ea786020225419d0214e29b1814d045040428d20a64602021546020224c2831804297506300960aa0c6022a2547140214228326049045223008908a300850841418f04042a8e040448d5
  | 5, 0, 1 => 0x5a310010aab06020215460202248283022420d5563010112a6c62a02a5418c041542834e04284506300a608a090010a35418202946aa41808085546301010aa886010a1146024214d28c40042845
  | 5, 0, 2 => 0x28090010aa310810a11488c04044ab41804284506301330aa0d382022541b204042a8304049315180900112a501010a4141b00214229b180849a522080851aa0c60152bd41ae3a044a8e28080895
  | 5, 0, 3 => 0x180908112aec6010a11418c04e82ab918042845363008908a0c6380a1141b004044a860404290506301014aa0c1010add46020a68c2b618080855223029a08a301010ad5430c04042a9b021420d5
  | 5, 0, 4 => 0x6300c108ab06010a1141aa02a46a8e021420d5063010580a0c63f0a11518c021422be180808557a301010aa0d53002a541820215e2830a6820d51c181010aa315200215400604042a1b040448d5
  | 5, 0, 5 => 0x180808590a381010a29464704042a80040428a4180a3010aa38601121141c50216228c04042c35223010534a0c10934354f0c02142291021420d5763010112a300850861418c1268228c84080855
  | 5, 0, 6 => 0x318065495
  | 6, 0, 0 => 0xc62a02a5418c5404284600386010a1141829a0428d606a9802021580030414d0d51cb86020215818c04042ce600ec6020215418c9a04284636301010a1180031814d045006c60202254193040428d607306020225818c96080856
  | 6, 0, 1 => 0x78602021541ae1804284606301010ac5818ca208085606301053411800c04042985000c60212694011180428450630085083581aa040428d600381010a35418c0328284607406020215818c02142496073d3820215819318080896
  | 6, 0, 2 => 0xc08508354d93180808560630085521181cf040428d6063150202a581c5180428461c301010a11818c0214484606315020225800e18080895a6386020215818c0548085606b81010a35818c9e04284606301010a718f0e18080856
  | 6, 0, 3 => 0x363014d0215968e1808085606b86020225801b180829a5000d71d021541ae1809c05606080855235800e2808085522301010a1180032608092506300852411870c0404290600301010a41418c5408092606080851235818c040448d6
  | 6, 0, 4 => 0x446020215418c04044d66000c10112354193180829a60630101941580034e080855363150202158003180448450630e810a1180221808085506327820225870c048008560030120021541d51808085606315027e1581d418080856
  | 6, 0, 5 => 0x3632782021581dc18080856063011d022581cc1804284606080851b6d818c04044da6000d80202154dae180808561c4c6020215ac9b1808085606b811d0215818202146ce606301010b61818c04042af6060808508358003195c0855
  | 6, 0, 6 => 0x64c6010a11818ca40428461c315020215af1b1808085606300850911818cae080856006c1010a35400c0484085536301010aa5818c0574085606b862a02158d8c0404289606315020a6981c518080856006c6010a11418c04044846
  | 6, 0, 7 => 0xf1b1808085606301010b6981ae180829a6
  | 7, 0, 0 => 0x6301010aa5818c04042896000c6010a11418c9e08085606b86020215818c040428d606315020215800e18080855063014d02158003180829a5064c6020215801b1808085507306020215818c04042846000c6020225418c04740856
  | 7, 0, 1 => 0x6301010a498003040428d5
  | 8, 0, 0 => 0x318080855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff83ff8bfe0ffe3557d567451f141dfffc0003ae0ebe2a27288715405462
  | 0, 1 => 0xff83f803fffa21c007c07fffe0fe004101060001f001caa82a98baffea1d
  | 0, 2 => 0x7c007555f541daaf2a873fe0a200fffffe755405400fffc50740005de3
  | 0, 3 => 0x1278bffffe1ceb83a80001f001dfffff8017635de3fffc000000001ff
  | 0, 4 => 0xeb83a80051f141d557d57fffe0fe00fffff877fff5400eb83a803ae0a200
  | 0, 5 => 0x3fe0ffe2ffffaffbfffb61dfffea803fffffff410106017605de2
  | 0, 6 => 0x7c07fffe0a2000000078bfff141da27e8877fe3fe010000018bfe0fe00
  | 0, 7 => 0xa2728873fff1401fffc007401c01feffffa80289ca21cfffc5002880a200
  | 0, 8 => 0xfffe8873ae0ea00fffff87450014000000078fafcea1c557d50757635de3
  | 0, 9 => 0xebf3aff800001e2f77fde77ffcfe1cfffffffd55f559d147c507451f5dff
  | 0, 10 => 0xff83ff8aaa0aa00ff83fe03fffffffffffde76d9fb61dfffffe77ffcfffe
  | 0, 11 => 0x3fffffe2eb83ae03fffff9d007c0676aa0aa62fffffe745031401
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc43f043f10fc13d16b4660f153c17fffc05030eac3e8f273caf34b5d277
  | 0, 1 => 0xfc57f05fffff3fc03bc0fbff10fc10ed3fb63c0ef03ec2e94b99f005c007
  | 0, 2 => 0x2c14b01ff15fc17fe73faf3f10f010fd6bf663410d010fffcf55c0000c03
  | 0, 3 => 0x3ffffffcc00300000050007fffff5403630d43fffcb51c00002af
  | 0, 4 => 0xf043c043418d098d3eb4fe3ffafff8fffff55ffffd150c3ab05030eac3e8
  | 0, 5 => 0x2c14b01fffafff8ffffcff3ffffffffffcb5034fad3f8c12b06203620d40
  | 0, 6 => 0x3a80fa3ffaf3f800000aa3fff1150f277cafff11fc130294099f410d010
  | 0, 7 => 0xd2634ae3fff0d43fffc051c0ee03ecffff0503f9dfebffffcf543c98f2b8
  | 0, 8 => 0xd3eb4fe30eac3e8fc57f05cf103c100000000fcfef3fcd04340400620140
  | 0, 9 => 0xf3fbcff00ea03e8f37bcef3f9cfebcf3fbcff3f5ffd9f10404040f153c17
  | 0, 10 => 0xd3eb4fe0b002c00fd6bf663ffafff8ffffcff3f9dfebfd16b4663ffefffc
  | 0, 11 => 0x3ffffff8c12b0623fdeffbc012806200a00260fffff7603010c03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 95 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 95 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 95 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 95 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 204
  | 6 => 242
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc08f9bffa771c47f0f13982eee004aac68cf9fa3afe4b80109a0bf80939771b
  | 5, 0 => 0x57063b51565e0ced5575390f54e4f1b351a3b2d95119d11f50bb5752502bc1974f73db9c4ee863a64c921bc44c74ffcf4c5286964c067c424b5b4b514adae0e1465417d645bf42a2458bc4254384b52f42610c214050c54d40385a923e6b77ad3d9a27c93b576e793b1f6be5394ce7f238c8b036386450d23818c687371896cc3673ee4635eaf8f7298a146228e5dd7c28874bab2800360326b1d8ce2648c24124e27e49243386d521f6eb2a20ffcb021e2cc11c1e0a5f821b8af34b1a0ea87f19b6afff18036114171b592b165fe77315a6fd3f153a3d9b10f908a00f86154609d1063809c765c508eed5630633712f05f9a0d905934920058fe465046a9b56
  | 5, 1 => 0xaa5fccf8aa2fb46daa29ca8aa799c0e1a16a9caaa11eebd4a0724e899dbe2504996530819845a47796aaf785954fc74a93fbddea93d7da5091e18cf19163da488fc078538f90b58b8f6cddfe8c433b9f8b3f08dd8af2fe898a40ad518819672d87087bcf86a4352383b4136c82e4d7b3812a60d67f9aff607bde9db27aec3c2779d81b2478ac52a577e4f11577110cd47026a4b66f130c416ed965846e8cd79f6d7b1e896a9c9a1a69d158c268c6344a682df6cd6813567f677d4d6966ddfc44666b8e206569ad8264b0ba1963ca810160df697860435e785fa859045f9de47a5e81c4ba5e10cc9c5aaf8fe05a95d7b85a6b8fb2591fe32f58f275c357708a57
  | 5, 2 => 0xec198860eb8d48c3eb28e89aea463e02e84f650fe5ea4f96e4628769e4480024e4471e6be44287ece43552a9e2b9b57be261e47fe21348bbe061e0a5ddfd62dfdc867b60db3fa983d836bafed72e22c5d6845771d6413f02d48c2794d460b7d4d450a32cd44c9f33d2917437d1fe0069d16cd874cec1e1d5cdd988accdbdb488cd9ab2e1cced2a72ccc89d52cb38e721c804d00fc6dc515fc6203fe4c5ac41f6c449e0cac16191f5c0734fb0be6689a5be3c19d8bcb49ce5bca2d123bca066bcbc5c9e7bba40534eb9b2da43b9844959b87cd21ab84cf1a5b832b54cb6a1236fb5a18456b4a4ecd9aee3ca75ae73dcb9ae3bda25ad675019acf9a60eaccfe515
  | 5, 3 => 0xff13b545fe3c47dffd860f4efa6469a4fa23f5bdf9c0a363f400521ef3829f75ef1af435eefb0bf2ed7f4cecec93a7c3
  | 6, 0 => 0x45dc8d8145812a0a443e8d71443616d942be05b73f84ea353f42ac8c3eeadb903d88d41d3d84d0243c699caa3b576e793afda520374878f83683c5ab3654b14c3645a9003602a4dc33ec86d532acd74430e710b82feb7fd12f3d66202d8211bb2d532f8b2c24e0c22ac1145c2a8e380129ce8d86294a298927ff330126cd203e26aa7e12267d034924e27e4922bc7a4a21de4b0821c360111f7033c91db20a241d0bb3ba1c1e1e601bd883b61bb76bd81a0ea87f19fcdcbd16a3bbb014abc54612a2c9fe115886ef0e7023560db58e820d8a78630bf0396e0bde243f0a53b1a809bd6021097b227807f750fe06a6168f053fdb7b0514ee4f0311d78203015179
  | 6, 1 => 0x8d9cd6c78bed52b38ba6cd838aafbc5e8a2872cb875596cd84db3f77823c89e382352505819f81f980538a1c7fa40e6c7f841ff87df55b907cb1d1a97c8fff5c7c3a39737c1ba1ea7b86ccb67b34c34d7b0c15be794e7baa7855a13877c0b9cb7620d9db7031f6106eef96c16d13ab906cee0d7a6ce020e06bf371d96b4aab856975341167cd6ed166e558d160e5074d60dbd0d85fb830db5ac8c95f5916ad9957fad7e157be753e573d001855d9e04755ae57155580c9555551b95153e31fd3532edde4522bbfd4520bbf62520a4c4050dcab0f50d50e764ff25d8b4f45f8dd4b8a6aaa49ad0c0e4970cc8e4775d636476ff342476d35a8460f770545e89c56
  | 6, 2 => 0xcf0cd2a7cc9ebb68cc33711ecb17515ecaa52767c72b645cc6174aa0c5880267c20ac5b3c1d923f7c13068fdbfd1519dbfbf85dbbb9986d2ba05fa9ab98a0a69b8b5244fb83c4765b79f8e82b784616ab751b9acb6522288b56b9880b49d7906b37fd439b2de7331b26e631ab0b497b9b0165ac6afeb952cae223ad8accde736ac6dc0fdac515e29aa0e7879a8640d78a848e060a82e3c32a8076183a7be4e76a67bfd7ba568b28ba3ae2370a3a686d79fb6d0a99dfb7ec59db35b619d0893a99b78b5e79a96359898cbe0799774e46f975c592f96ac916194d83cf59252773d915af28d8f977ff88f6d2d8d8ebfa1028eb098a68e8afcb88e7b60388db76d59
  | 6, 3 => 0xff34a24cfdcc5a23fd811e5cfb6b3818fb1f86a4fae0e8cefa629f43fa4cf9fdfa30de8bf7dda331f71d06d6f69f542df446f352f34f8eabf30b1520f1ebed43ef7a6457eea369e0ee03d179eb7fc965eaf55d81ea6291c7e8457dafe7827e65e4de95fbe412e5d9e38338ebe36264dde35cd0e7e2a538cde1e8a0f2e1ccd6d3e007b707df321008df16e2f0df139509deaec489de5a4849dcbcbfbbdca57dcadbed0874da270f2ed7c2ee4fd73226bed6b34f7ad3ae3228d2ad1fe8d0d157b6cfd813ffcf99e309
  | 7, 0 => 0xec19ac9ce9475e4dd975ad84d37ae575a2db35a486a435237f3856a26bca2ef0578aea253f42ac8c3c6da0a33b576e792c66de4114f99a1c14de6d0405616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x182208913008060840900a04802016480c4020000840000030800004110001014402d021480400000000000e10140804402000284019264100800000040001420200000005826010080000005681024020a0388040000003000000030101c4020000001c8262100000000026880c40250038805a0051002440e200
  | 1 => 0x18a202002044040060080800801010010a202003244040001080800c110100082202810388050205100800c810100098202c90088060864900800c51030000c202c903880400620803240a2014080c4020032040004031008008410042804402000384012007100800c91000301c402850388040c05100a140a201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1440c2001040
  | 5, 0 => 0x21531630e1155094c449140f30e34828c2ca2092041041c6
  | 5, 1 => 0x64480e38831f49178775c11b1da40e1166583ce388204117
  | 5, 2 => 0x4902092484844198e58d99043a388b40821964f321215850
  | 5, 3 => 0x20f92d69012c26b39a1aa929a6842754998830e9192098dc
  | 5, 4 => 0x3a6c5124838834e104a8a8ce20468920a508c2f2107a1b8c
  | 5, 5 => 0x410d6d3e4d2d5cea68a0b30abc4109cd5ca425012d90a21c
  | 5, 6 => 0x384a3625e1071c9594
  | 6, 0 => 0x57c50951adc89395493efec83c950840f54e69aeb9e37110
  | 6, 1 => 0x514404215bd5250f4e43c27e3f9bd54153bdec9404bd4395
  | 6, 2 => 0xece3f9124e88a0e3d532f40425513be743d4248e4491512f
  | 6, 3 => 0x254e8e23f20e249f796553d541455523c544515e79bcf22f
  | 6, 4 => 0x42f3cf648514610e74415e529153d554e54c55521220854f
  | 6, 5 => 0x53755552f66f39554fbf427855051221ae7ee55e0e388555
  | 6, 6 => 0x40e648108e90faf3c8495239694108f953bf41540e6793f9
  | 6, 7 => 0x3d539041054e48cff9915514554
  | 7, 0 => 0x54e38e38e38e55538e38e54e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 2 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 5 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 6 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 7 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 97 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 97 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 115 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 115 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 4, 6)] (by decide +kernel) (by decide +kernel) low_53

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 0, 4)] (by decide +kernel) (by decide +kernel) low_57

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 4, 6)] (by decide +kernel) (by decide +kernel) low_60

def isoMv_59 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_59 : Lower dom_59 roots_59 goal_59 9 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (16, 0), (3, 2), (3, 7), (3, 11), (3, 19), (4, 6), (4, 36), (5, 7), (5, 37), (14, 6), (9, 8), (12, 8), (24, 8), (9, 11), (14, 10), (26, 10), (13, 15), (14, 15), (16, 18), (16, 48), (17, 19), (17, 49), (26, 18), (20, 22), (20, 52), (21, 23), (21, 53), (30, 22), (25, 27), (26, 27), (29, 31), (30, 31), (33, 32), (33, 37), (33, 49), (35, 34), (35, 39), (35, 43), (35, 51), (44, 36), (45, 37), (46, 38), (41, 40), (44, 40), (56, 40), (41, 43), (46, 42), (58, 42), (45, 47), (46, 47), (56, 48), (57, 49), (58, 50), (60, 52), (61, 53), (62, 54), (57, 59), (58, 59), (61, 63), (62, 63)]
def r1sG : List Nat := [1, 4, 16, 3, 3, 3, 3, 4, 4, 5, 5, 14, 9, 12, 24, 9, 14, 26, 13, 14, 16, 16, 17, 17, 26, 20, 20, 21, 21, 30, 25, 26, 29, 30, 33, 33, 33, 35, 35, 35, 35, 44, 45, 46, 41, 44, 56, 41, 46, 58, 45, 46, 56, 57, 58, 60, 61, 62, 57, 58, 61, 62]
def r2sG : List Nat := [0, 0, 0, 2, 7, 11, 19, 6, 36, 7, 37, 6, 8, 8, 8, 11, 10, 10, 15, 15, 18, 48, 19, 49, 18, 22, 52, 23, 53, 22, 27, 27, 31, 31, 32, 37, 49, 34, 39, 43, 51, 36, 37, 38, 40, 40, 40, 43, 42, 42, 47, 47, 48, 49, 50, 52, 53, 54, 59, 59, 63, 63]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [23357056295942]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 164
  | 5 => 1265
  | 6 => 1771
  | 7 => 685
  | 8 => 146
  | 9 => 15
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4f9fae7c47ca85d946f0024a463f374d463b37ac4512b37944dbc1b043ead8b743857e9442d60015429e8f6741c77a703e52771b3da22cd939c3f5dc3903aff035dff1a0335c2d40330a3b6b32c95c2332a057b731dbe6b5311f69a2309a05c73096172d2ff843fe2d6b852d2ce6bd9f2ac34e582a0149bb29ba7d47285697e72762d68b242851bb23347c9021aec2c61f889f4b1e4bdf4d1c173664194ee9b7191e595f18ec70bc18264a6817ed3a0e17b376a8148310020f0e58c20eb1fb1e0e5ed3cb0c8b75b60b9d359208c117e5088c271d07774e7b069c0cff056300d50534d528043d39560307c81f01bbc6a20121d2cc00ec99190082f696005c0572
  | 4, 1 => 0xb72f90cbb6d4acfdb5d71465b5bbc50cb4e62b6cb0fb677db0c2a678ad5fb0d1ad3c7726ac9ad083ac162d2eaa49d282a9131f20a82c456ea8108f8fa6f1e759a5a1b2d9a507e690a3456bf2a2f9208aa2d03e47a263c7b9a0fba7bba0e4dff09ff3f6f79f4e41d79e66d7e29be2378898758b6a97879875942c32b093c4b78290a0f9328ed65fcd8d08f1ae8b571ebf8a032eca89f015c087bb1ec2870af8f2859ddd7283eba8608271444f8266472a7b5f6bdb7b227aac7a63624b7a5cad527791edb974eef422749bd7b4717d87db7009680566877c2261bfd68d5ee779565c7cce34580ff972564cfccf56019ee6553f9a49533ccb22532b59af523a70b6
  | 4, 2 => 0xf59ada0cefea38adee9c7f94edd5f813ece50f1aea8759c0e79345cce4021f6ae3ed4fa0e0846073e05ee504dec06bceddab932cdc00f706d9c210cdd835efe8d7df5025d7add033d6bce73ad53a071dd51db4e4d4067f06cdb64f35cd2c018fc93917d8c8411844c6fa04d9c69fbac1c6429552c0c2fc6bc03d93b0bc74b15cba9955b7b9c20870b7eb54ffb7b6a5f9
  | 5, 0 => 0x9eda03c09be545809a728280995e27d09954033098918d20971c9c90931aa1f09305068091a3c23090296ce08d4921b08d31700083b6c0d0814bf23080e936607eff63f071f336606f6ed7f06f3a6f706d70ba206b562b106a00f140673e2ea06473cd806218f3c06165e1705e5de6c05b6831205ae2bfa057fd03c057129d9056ba7ae055f37280526d29e051ec4310512b30104fb75fb04d9455d04a1aa7004975bbe047c53ba04249e4403d061b00396528c03642b9803343d0c02cd9c3202b9ad990285c58902260d430204843001fa4e0d0165c2ba0101430e00b55c5400a13489009a8014009969c40082f69600772d3e005c0572003461b3001aec4e
  | 5, 1 => 0x15b3590515ac63e2158b20251567f9e314d586a81492d28213f0c06313c891c413c574c813bce402137abc721366fbc41343677d133aaf8c1319d22012cf2b211298bfb5122bf93611ff0d981183d50b1181151011440214110a6e2410ea671f10daef6f1081fd77102dcb2010228c5f100f86f60ff0b2730fe392de0fe15c6b0f42ed820f1802840f13be600ee459850e9d3a8e0e7841fd0e781d0e0e6dbcdd0dfe17eb0de557d10dc37a800d7abb210d6f77f10c3dfa730c3abab00be2ccda0bd9a26d0bb6fb900b9d35920b6c4ea10b3c2aeb0aee783f0ad1c9c30acdae890aaf87c00aa092b60a6b62390a6a0b640a6517cc0a45bb890a264c420a20401a
  | 5, 2 => 0x22ff6c9a22e26a812299ecfc2201c8d621c363f121a702d521696a1f213a4e3420fd704620f245cd209af93f2048cdb8202fafd32000cef71f9f12791f7ad9291f77659e1ef34e5c1e7208181e5310fc1e1af5ca1d9457671d8197c41d4185dc1d2d272b1ce409e41ca593521c3277b81c2b81be1bf1d1e21bce29331baeda231ba73a461b893cfa1b398ef61aeb1a0a1a18e48319c581d3198ea166197eb439195e22e11957a72d1935d234190e8492190cc96d18fde84118cf7bee18c6076417d0128917c9e9d617c2bb071780c93317275885171ce90716fd182316d5101516d41f6816bb2b3716b9ead7163821341630e20b161b388315d4da5e15c2cd5f
  | 5, 3 => 0x30d86434305e003b3031eeed3029fec52ff175412fd1e3592f661daf2f4fa0902f2213922f1115912e96f9512e4282332e1e816d2dc607242d7b507d2d65724a2d51993a2ce8111b2cb849752caf2fbc2c4ad50b2ba098a42b92ea0e2b8e89c12aeb28342ab26fa92aa2cdc62a9b1d2c2a7eb2ba2a6a0cc12a3124952a10922229cc98a32981a231296ad24929690d79295972a0293f3e0f293be9692933e34f2924d9442855e892283d87cf27fd5e3e27f92f8527dafc0c27552b902746585d2742c00a26bd6193269f3ea1268ea0b02677f12b26712305261a424325d43bb82566e68a253f5e4624083abc2403262123c9554c2363a41d2333f6c2230f3b53
  | 5, 4 => 0x3fdb6d2e3fc160903edfe1543e0274f03de863d73db83c043db837e93d70f6523d2ee8eb3cca46ff3c64a9e73c48beb23bbb1d2c3b88f0be3b31b45b3b1864e63b0cb4673af2c27d3ac2db0739c1dcc039af05aa39a077d0393c3f5c39249165390561f738ce4ab938cc8ef438b89a7d3883dba6388285ac3815d92737c48e3837bf126337b113203783aaaa3774db0f37499be037079d12368c4d243664afdb365efd7d3611799036101a5135e9df3635de698135978265350940ef33a98e4833a9389233329118332dc6f332d9b14032d1db2032c4e9a532bc47b1327d4f20326edc3032642e8a3226f50a3207275c31fcb8d631cd8fae314dc35f31347b41
  | 5, 5 => 0x4ed037314eb5ef074e7c1b094e7709974dc51f524d5a788b4d1dd6504c6ae3c24c5235c44c472ff84c3458e24c0e63a34b539df14b2300714b09508c4b01782d4af682034aeeea4b4ac92b954ab929b74a998ca74a57d8804a14890749c9f5be49b031c349a6019f4972cf6e4940f4a54937e40748673a1c47e555d9476c5115475a98b24753479d46ed2ab1468593e1462f9226460b9f2745ce6b1745c4b02945a380794581d78845682d1245386dc044ec16cd44964900446531dc44435b2143f65fbc433c67604319928a43159c8d4303c23143024cd642fd81f042b7d8cb429276dd4266b1f442559f19421d3e4841750fb1411ca84740ba5b35403b1d60
  | 5, 6 => 0x59922ef05982715c595d036f58fda36458dcc32758da9ac958d827f558697f7a582c66cd57b8084a5777da99577448bb5760ae69574cf112571b19ab571a814b56f8895656e9d6a9566b056156637b6156019ee655d8338155a0943f553f9a4954cba1ba54c4e0ad547a39f75445489d540726eb53f2afea53bc91ab53a1fb7f539d5ab4539c4d2f5377df45533baecc532b59af52eb2dda52bacad552503686524f3fc752473149523a70b65232a56c522ada6851f3965851c4421551a3e23c516d6bdd5165348c515e6709514fd8cd51259814511d57c750f0bb1e50a53718504a47c04ffb85f44ff3779a4fc4a7b04f991a154f721c004ef8e50a4edbc36e
  | 5, 7 => 0x675653076709fca66696024e66647985664f3b0466143faf65d53841658998ca65708f52650e254364ed56386473711864448a4d640bafd763ac435a636caced63318ff1631d20fe62e0ed1762d80bb862d681a762d2820662cf9af86286855b624f96f561f76f3861d7ef76619813346173c35e60dc747360a3cd1e608ebb0f606bd4956067f0896009fd835fdcfd015f89d7d85f5634615f3d5b4c5ee7ded65eb290565e8e37bf5ddea8455dde6d525db5371e5d7ab52b5d24e8715d1d88565c8133555bfcd70c5b7663e65b5cc2155b56acc35aef300e5aea3bb95ae9c1755ade1af05a9c1c295a6b08575a58fc2e5a4ec50f59dfebea59c6c9ee59ad9a41
  | 5, 8 => 0x74b401d07487fae3744643b3743823df74352af17418eb2d73fb6457738926e8733a626e730fc4ba72d6282371e6016171dd747d71c2f7cd71bd7f4a719526fa7118a3b970e425ca706d6b74706ce9b07054381e700092636ffc92c26f7e1ab06f2b48c36f22f0606ec93c4e6e45ecbf6de602556ddad9b26d9d3c006d6c60e26d5a187f6d4be60b6d495aa86cc0152a6ca9a89a6c9dbebc6c4976986c43ef166c0509a66be4fd3e6bcf6c2b6bc630b56b89d0fa6b63203b6b62165f6b3b1e056b36c0246aa49a706a9f4e1f6a49311a6a48fffb69a67ef369679203695ba70f693924a068ebd40e68559bb867fd7b0267f030bc67e896ba67adcee767888b22
  | 5, 9 => 0x8203c79c8201d1da81e6076180e8e5af80cfb15580c97a4280c544b280c11a6680bf900080b6900880748aca804e488a7f43516c7f3100787f154ff07f01ec747e4fafca7e20d1387de3a61a7db5531b7db2ec427dae18197d96fa6c7d6db6ce7cff79107cfb31ee7cb109fd7c47cb797c2a71b17bfb55c67bfaf5ed7b8811747b47df507b4273747b2c4f4a7af218017af0b7657acc06617a696dba7a1a13fc795c98be7914188e7898c919789168ad782b1a3d77f99311779e9863773baef076f8c450768adcf27672b88a763fc8bb75f7536275cb3ac97539f3df751cc1c6750dde8874f7bb3274df19a474de861074d4c0e374c6f80974c3c63674bd1c4c
  | 5, 10 => 0x8f73aa3d8efe98518ecfe50b8e8974478e841d628e69aaf88e14d2358e10459c8deaf4ec8de800858ddf34d38dbd8be28d7d4f438d6cafca8d1783b68cfc52f38cab9f4e8c4c2a678bd9cefc8bd426b38ba3aac58b93c5468b847ceb8b2d7fa18ad89d7d8a8e589d8a88ca7a8a398db98a25c9e489f15a538959fef488b905b9887ca69a88256563880979e787bb1ec2877b6301875a141b8737b88a8700ed2e86b4b4748687d0fa865cb270863e294a8627dd2f8508a0508505fb5984ef201f848da035848846658442a9c38416788383a7d0088381c772836ab75b8330f848832fa174831e231182f9051382e7514882c2ffcb8285e59b8221b871821039a8
  | 5, 11 => 0x9c2bffaa9bddafd99b73346d9b6752039b3ee2f19ac50b089aac8b539aa3eab19a75ed8a9a2e29a499e96da999d0dddc99c7e9e498d0616798c37c8298b6f9c2986f3c6d97a937fe97823fa497806d30977cceb597435a34973499649725d3ce9704814396efcfaa96ebbc0f96dcbf4f968bed9f962d234095f2bbed95c8853095b64b8095af8203958750899548301594f1721594c6000294a6b0f294892bab9482e4529477752e94727ebd945b56239379a20f92fe238e92ca6e9992c7239a92c13f88923a12d092127e0491db132a91d0ba6991c8a4a491c75f4b91b7b0f191979c5091863e7c910adc1790abd82e90523dee9010d2478fe24e5b8f7d0962
  | 5, 12 => 0xa8114c0ba7fdc6dca7fd1972a7bdbb29a7b0d33ea7a96b89a754e4c5a6f7d1f5a6eb47a2a693bc23a680dbf6a6752781a65eb04ba63ea02fa5e65ceaa5e4c81ea5e3dfa6a5c719baa59ac689a57a3149a5600090a5264c78a5097155a4bc7670a4560da1a446cf39a441e13ca4388b66a433d700a3a8b004a36b7a29a34df21ea32f9210a23527cca233c038a1f4b3e8a1e5b872a1a24848a13e79d6a0f5350da0ef2716a0a5f383a06ffa6ea064880ba0621603a02934a49fe2941e9fc2a48c9fae6fa29f849af79f5438bf9f5420d79f1ebacd9f088ea99e8048ef9df6b9209ddc48999d7e2df19d3bba509d0756149ce312619cda17479cb942f79ca194ac
  | 5, 13 => 0xb1276b57b0c2a678b0bc72aeb0993b13b088ec1cb07e0adab07c0c58b0619bd1b0444be7b0307cb5affd84d8afcbf0c3af8db99faf879c18af85e83faf80fa51af686599af6544b0af507a48af325110aefd4cc6aee9f7c7aecd3f04aeabb943ae68da10ae5d54c1ae14fb9dadc43629adbb858dad3399e6ad30074eaceb3499aca16517ac99c1fbac34fb71ac329f65ac2e736fabfde08eabe12065abd7bd5eab429f14ab24d6daab199aa8aaf352b2aae412d3aabc8d86aabba0a9aa9e2f96aa92f897aa92a2e1aa910001aa708d0daa65cb0caa13a3d0aa0792dcaa069fd5a9b9ec9ca9b65288a985b593a8d293cba89fa76aa897a131a873357aa8688cbe
  | 5, 14 => 0xbdc7e31abdba7659bd8d08e5bd8bf66abd5504a1bd1a3a6abcbfc1a1bc98f708bc1de628bc140883bbfdceadbbdf49c0bb9e68a0bab20cf7ba80dd6eba6dafc5ba671f2dba173bf3b9fee856b9f60ea3b98c59f3b958318eb95431edb93eb511b91d8561b87ca740b80e238fb80c0ddab79fe06fb774a140b7719e32b6c74f69b6c2cd79b6bdde9eb6a2d8f7b6956f4db68fa175b650f300b6496692b5f0cd61b59f2282b5562f70b5417f58b53a76a5b5361604b5190cc6b4ea7824b4cbcd05b4ba7b04b42351f3b41ee2cfb3ce75f7b39dcab9b32a5ae5b2c87b55b28b714bb263a563b1f4f9abb1a3465db1751923b15ec5cbb13b3ab1b135a270b12c0cf3
  | 5, 15 => 0xcb7621cecb65dc6ccb4c0d50cb106782cae48797cabafc00caa5def8ca6531c6ca2f5170ca14a330c9f9f478c9e3f7f2c96ef736c9421e8fc93bbf80c901a4f6c8a709e7c87cc2e9c8641640c7d39a3dc793e3d9c752af32c71e7e30c71c0067c7144242c7025c5fc6ee9997c6df98c0c60f0b83c5dac54ec5d9f1adc5c8d553c5c13631c5aa6e5ac55445d1c53b2d6ac4df3974c423f173c401275bc3f94efcc3b79009c3a13460c38a3a45c2d85514c2be8294c2807e4ac268e9d8c1e48bc0c10d21a1c0f3caa3c0edd291c063ffcbc0037bbdbffdf9fabfc134e0bfae5dcabf4519a0bf030810beccb769beb87a3ebea6ca54be0fc643bdca914ebdca147b
  | 5, 16 => 0xdb015dbfdae33eaedac5ed95da39197eda037759d9c2f406d9b6b2edd99ba54fd8fbbf89d8e886b6d88fc5dcd871ea74d85801fed8468969d80ada9dd803e213d75dbf29d73bb144d712f212d6f16401d6f0133ed6ad0dedd6728bfad619703cd5b022b5d5717420d4f61125d4b54727d4ac33ead3e1cab2d378e91dd37325c9d2fb0868d2f6fc7ed2d03949d28ddb11d28c1a6dd2848568d25f9ff5d24eb4a8d1ee282ad18823e6d1615649d124fddfd1243d9cd0b881d7d0b85af4d0b4d02bd0b3fc98cfe96702cf98925ccf95c875cf87ff9bcf72278ecf1d28cbcf1871f5cf03c1ecce63d1b2ce4a2e7acd94e100ccea86b9cbb60e13cbb01b73cba49ca0
  | 5, 17 => 0xe882aaf6e87dcb40e83bda58e807ee63e802e66ee7731b7ee7395aa0e6e608f2e69f4a59e664b257e64a1e78e5efb19be53bc5e5e539f371e4e6d176e4d07358e4d0323fe496821ce40d771ee3ecb5bce38d2232e35eea00e340d6cae339cc80e31c1f55e2b2f1cee2a71048e239269be229e5f9e1a6a239e11761d9e0dd7310e0bdecf9e04ebde6e001d375dfe4ec58dfdb27cddfc1a9e4df8cd145df682f4fdf5c5b8fdf0ecd23df00bf13dedf703ede68d79addf1ffdadd2d266fdd2b3230dd094ec6dcc2d96cdcafee38dc83e878dc4aa2c8dc39b80bdc24fe46dc233139dc17b523dc14efbfdc00f706dbe356bbdb9a1f1adb8221f8db2609d8db0f501c
  | 5, 18 => 0xf598ce88f58a3e90f57d72d0f5735c13f5488730f4f32c95f4c8946ef4344280f428f58df41abbdcf3f4271ef3d8aeccf3cd35faf3bd6a37f3251106f3222d5ff2f3465ff2dca53cf29970f9f26a3f90f2434736f22bc21df1fa3af1f12e2680f02e5e27efcbe2a9efb279a7efb15bcdef66ea23ef49888aeec04032eebdc42ceeb77d03ee54f3d8ee1b9c44ede64d30ed8895d3ed65cd34ed244e47ece286c3ecdb4254ec92400bec91c1fbec8e455cec0fd2f0ebc48c4febb5c9f5eb8c3b3feb6dd9eeeb6d8438eb6cdfc0eb4fd57ceb151914eb0d6385eadeddefea9d70afea929287ea6f4614ea591d17ea4d9407ea2295c5e9f6cacce9a42a4ae9933434
  | 5, 19 => 0xff888ba7ff7d7e02ff5bfa6cff1ee458ff0e661aff094830fe5c703dfe49df87fe3f02c4fdfdd228fd8a33befd6b5f3bfd3ee118fd3a8092fd1baacdfd1700e9fcf62f5efcb6d307fc78ba6ffc634fdafc476e37fbf6ab82fbe6af41fb5cd5acfb310200faea8740fadf8a1bfaddde30fa7fb7e7fa346afafa026586f9f25bfaf9e2bb7df9b766cff931a858f8b6d7b3f847274af80cd8ebf7e55981f7e44dfaf7a419f3f79eadd3f7108f45f6ff70dff6b83ef3f653903ef62b1991f611cd7af5e43d38
  | 6, 0 => 0x9841f0809525b71093050680929537308f24670088367700878c361086b76fd085c9dd0084dba92084075ba08149ced080129fa07c2883e07b78e18073a4fb406ef923e06dc6efc06db970606cc32e506c07286069e5180068e1526064da0aa06319f5906314fd506218b2605f6923405f2390605dac8be0589753c0542a98c052b85ef051578710505ae420501449404fd5b5404a23464045311ed043a10170421497403a6c2920396528c0340ba0c0335d05c03020d6b02c9ef9802b2d0aa029603a30294feb1025142a0023b461d022c5e9501d341e501ca8b3901a3aa9001a1a627018ebefd0119c50f0104bfa50099983f008866f5007dc6db003461b3
  | 6, 1 => 0x11d902e311a302e51183d50b113cbf731130e2181123920f111013dd10f2c84c10dbffad10ac701b10a92eec105fe7ea10541c2f10442e15102522040fc649730fbc9d250fbc17cb0fb977b90fb5a8760f93ff850f7dc4340f5602400f41b6b60f3e13520f14b91e0edaac200ed62a300ebee5290ea215f40e8493060e824f7e0e6bfede0e5015050e4687f20dd252710dce7d2d0db326460d5af08e0d3f6fa90cf015480ca797ba0ca106c20ca0f3af0c3d816a0c2859470bf5b32b0bf2e5000be8c7ad0bd688000b90fcfb0b8123bd0b4143110b28fa5f0b233ce60b19123b0b0eb1120a79e76b0a4226700a41e79509c6fe8309a72828098fd68f09888c68
  | 6, 2 => 0x1ba5b0741b85f64c1b6de7df1af9e8121af0ca351ad46ca31aaa7b0d1a8646a91a7204331a3d695419fbafa419bfa2ec19b7bcc719b6ae051951861d190b0d0718ceaf4318c22fb218c097a818a926c718a27795189c05cd188b21e417f3c5a217d0128917c4536a17b7091117a7d3801781d19a174cd1411739f84b1722bb9516fca61416dcb4bf16ab304e169ac54d168b040c1684e710166b760a1633fcc5162ed42d161d2e7d15d0e31515b0ddca15931f9f1588e7f3155cedf015095e3614fb6aba14e7729a14a5429b1425ae9914229bc113ff6c0a13e5733d13e308bd13de8cf3138e24941376b840130b7a4f1303683512468671120aa66d11ed67c1
  | 6, 3 => 0x23d479c123a2cf9b2381913c23788a2d236152e5235d55c42335d0772334e39a23246e3622f7815722e9cffe22e26a8122d96f6722c9814d22b33a21227fe2c6222f957921696a1f216403952157b801213e3b112139e8a321320295212df5de2118ea5b20d5d2cb20c09a0520b4ddd720a47357208a8efc20765c63204401ad1fd022c71fb2bc3c1f72930e1f36f4e71f34b7291f2646e71f1e24071eddc9b71ea4142d1e93c6141e7d18c11e77a7091e6e948d1deede391dd833a81da8901e1d8197c41d33f1841d31ca6e1d309c291d2888671ceb142f1ce388751cad19f11c5959461c3e77371c1c50f91c0ddfa01bd7e3af1bd4bf171bc7350f1bc2f622
  | 6, 4 => 0x2e7c94602e75e35a2e729d0d2e728d9a2e56b24a2e3b12b02dcf0c8e2db3b9962d6551152d59bfdb2d5327a42d33bdf52d23aaac2c7c5d102bea17732b2159052b1e6dd62adbd0342abbce902ab741bb2aa2542e2a79ae5c2a37e38629d808bc29a54fe4296ae33c2953156c293be96929127e0428f54f4928ea0bf2284533b428347fec27e4463827c9bd3927a1a068278a38ab27858f1b275c76bc2724ffcf268e3e8e2677b9df266f528e265ae79a264e85c626411400263d791a2626efce260eff0925e1ec3e25dfcff325acdcd725a3871e255390df24e3164024afa75824955f822476ca782472baf92402f10423f8cb3e23f7940623f6114023dba0b9
  | 6, 5 => 0x377c4b0137747143376cd4df376c407c3747bd20372ecbf5371ac93a370eaf3e3643d43f3607a7a035fa780b35cb357c356c2d8d35649cd0355e90a8355d4a4f3510c63b35078d1134fca4e634c6c66834b30bf93490abff3468323034588cb13379ba00334b8cc6332f5f6e332b4fe83306172932fa205f32c954e532975e4532907ee43231f78532153dff320cc73831bc481f3189cb2b3185f63131822be9315fdbb4315ac4c83156669f31242efa311c24a330fcfa4130ec7c8830e6192a30a7e0fe309d87b63065232c3039c68930229b103012fbf02fb9ef3a2fa6840d2f68dbad2f3d33222f37218f2f0eb23e2edc20502eab61902e8506402e7d17c2
  | 6, 6 => 0x410a597840fb6cfc40dd593140bc98cd40609fa64056bf5b404cdd2e4001603d3fe639e63fd6401b3fa687ed3f58dbb13f4dba6b3f1cbf503f146c623efb34903ef0ae0d3ebb73f13ea54c523e5d9bf73e36b4fa3e28a1323e0d7baf3dd27eeb3db5fd8d3d9f388f3d73f9603cff01943ce95fd13cc225993c61e29d3c4d45363c48beb23c449e5d3c3518153bb12af53ad3969e3a22aa133a12db173a10c1e439f52b6439ef6b0139c2e394397ab93e396e6fe2396d0d94392d2fc63923bbb03923a85f38fd0d1738f1b45838ebbbb538ce4ab938ad14b638773ceb3830bc713827a0bb3811a6df37f451cb37dd315b37c3253237bf933037be5c913799339c
  | 6, 7 => 0x49cf86ab49c1ffab49bd8846496cc706494f93cf4928b34248d48970487fd66a487e25ad4855013f482eac82481d94ea4801428c47f3878a47eb6a7f47e3e3e047cbae3c47a230734798a7ba477cc7c547484bab47432dfe4726d6094711a10d470c79c1470569a84701571b46ed2ab146d893b046c446da4616e944461402a94606c48b45ffd7f145eb9da145e8cb9b45bd6d7845573511451afef045019095449ea762442e0180440f1e6343fb68e74344094c4302a3f842c0f19f42bf19c142b2a73742923fad428bb99d427cd2f34273aede427337694264cba042407e5d421360a341e6e179417ae7e7416173884141b5eb4140f91b4129f3bb41204cd8
  | 6, 8 => 0x54628e1054372746542b67d7541e224d541d848453ed6d4e53e35bf253a74a8d53943920538f46e5537bd85d5342fb7d533da278533baecc52d03bd152b5c7415258b9a8523f42dd5226f19252004e8451fae4cf51c3f49751af73935165348c50ef569d50eb2d6550d144ef50c9b3b750b7bea550b1d65b50a5371850a1b7d84ff106294fc4a7b04fb10b874f4176af4ef0d9634ee735d54eb6a1794e1b17134d8ab0624d7924344d3689ee4d289b634d2576db4d01b47f4c953c9c4c7839314c7053234bd949cd4bc08e514ba9c67a4b7707904b744b594b5eb0d24ae0c2844ad76caf4ab5b62c4a77dcad4a5fc13d4a3d950c4a24913b49f432ef49dd5a81
  | 6, 9 => 0x5f53842f5f4a9b165f43b3b05f039a125efdfc4e5ee7ded65ee789205e8f1dfc5e0369be5e033a335d98a24a5d6983665d6014675d4ed1fa5d3b09645d1e93285cef029d5c86ba0f5c64b2225c190d8b5c0b77df5c0324f15bfd11005bb281d05b5a9fd15ad2332c5ac8b5905abf7ac75ab2698c5aa99b895a9dd3e95a168ff8594bc83758e965b558d0f8bc58c837535862ae4e581b6f7457ed804a57e1724057df536457b9fa2857a417ed57877c06577d6b105777c4f5576d914b57419a355741036556fa998356f1390656cc99795679a48b5678dcb2563e13da563551e7560432b755e537df55e06ce755c485a855b204db559a370b547a39f7546329d2
  | 6, 10 => 0x686778e66866bb1d6855cf026837822468375813682bbc986806512e67f2a05967edab5c67d1933c67b535e567a2fa75679029026765b30667620e54674149d46721a6bc6709bc6a66ec3f4466cc131066b0bb0f6683ce77663b27a0660a19c866012b9565e4447865df1025659b63966582f2126516e2a664e5076364dec85e64ac44ca644b4b82642f0ce664281b3963b9771b6399bfda63942b28638e5c056336999d632c7e8f631b04d462ef63ae62e0ef0b62c1fb3862786e9e625918406223af9661ff20d561fb574661d51da561cfb81a61bb5ffb60da4985607ed3b4607c295f6046b6fd6019bfa35ffe776c5ff25a895fee39f65f62676d5f59e55a
  | 6, 11 => 0x710cbba570fae0f870e1b2d6706cc0626fa3826a6f7455d56f60b4296f4694266f0772926ef9c8d66ee6b62b6ed9fb246e5e94f06e5d80296e57e3186e3c24346e231ab86dec9f046dd1b4df6db1ff6c6da31c2e6da08eea6d8b44846d7eceeb6d262d746d2327216ce71e2e6cb551926cb3094e6cae13d96c69062a6c4d4c556c280d0a6c1d9e7f6c16e3066bfae95b6bd11b6f6b9d073f6b6d77ad6b0e53f16b0d28b76b0535a76ab609966a73f5d76a5b0fde6a52bcf06a369de56a21b44c69ff1ae469e786e569d4048f69c0e0f969b8d1a269b53105697fecbb696ad3b1695e42206916773f68fef7c368b249ee68aa11ef68a7a118688c565468777da7
  | 6, 12 => 0x7a3c25a77a25e4fc7a1a13fc79f7fc7979c69d0c79bc32cb797cc6d67954cda67913c30578c1a03b78b774c27898c919788f6d00783864ad7833349d7825953778018d3477f6c0f377f034ca77e98ff977d06b7b77b74f80779d94377787a90b77826a4b76f852e97698eb41765e1448765bfb5f7647a11a763fc8bb763a80c6760ab62375d7dd35759a0e307594edbe759043da758bf72c7586fd8d756f724f751daf78751bab0f74f8e19d749f5a17743f26077438a26473e95212735d0d5f7323a66772d0e81672a231007298e9407291982b7267c7227227605b720530a771c3e46f71b1ec1b71b11a47718b935f7155af46714b803c7125c04c711c1d12
  | 6, 13 => 0x82eb2c2e82de5abd82b81c2f82b8183a82b62b27829f8f3382896494825d45b0824a32408238ea1182379749820e832481ff9baa81b29a28817f1c0e817bd9bf8173a275815f5cb98138c17181384c898123886d80edc57280c1776c80b4beec80b0bf4b80874cc5803bc5c0803247397f9876577f6ce9e87f4dc3567f3100787f1952057f0656227eea0fd57ed29f8d7eb62fd37eb1b1de7ead60427ea843a57e7bf3067e5f215d7df9132d7dbd22e47d98f9217d7441b37d62b2297d37d54d7d36783c7d0fe7657c2a71b17c0f957d7bb570f57bb296eb7b9b291f7b936f307b88984e7b86f4d87b793e877b47ca6d7b2f65277a9b14197a9812c37a875ad9
  | 6, 14 => 0x8aface1b8af3702c8ae53e908ad375ba8ab887d58ab48abc8a7babda8a5441d38a3ae634899d27e28983b115895432608933a49f88f387ac88ce06ba88b905b9888bbfce8888c9e7885c303c884d2340882ad8308821ee4088114a648803dc5087bc307387a1c17087a0fe478791457587849f9d8782db028740178987069c66870417c586f184ee86f0bd2886e6ffce86e6438786e100ac86d1e99e86b4b474866ea54a863e2cfa85e8bae285e4e7b385b7a7b2851e3c78850f58f284fdbf0784a1329c84675516844557be8444082484349433843355d1843120a884267503841fd57c84167883840f494a83a7d00883898bde838825048386d59a836ab75b
  | 6, 15 => 0x94acff859477752e93fd700b93d6301593c2d2a093b755e593acac0e93a251dc933a1224930a02e492f6d08f92842cc49254637792484d34920f70549203136291f50b4b91f46d8291c9d9a2915e6f5a9148bedf9118a4b490bc2a3990aedfe09090b599905de05d904bc5ee9044a810901f983a8fe665f78fe0c7608fd42ff08fbbcb748fac89648fa09b768f666dce8f346e288eaa24fc8e4642748e4278e58e3c10508e1478db8e0deb868e0463168d92e96b8d85f33c8d7978088d71ed5f8d40b3488cf742d98cd663c28cd50d7c8ca14c408c3bafbb8c1bcc5a8bfae5058bf6b3bd8bebe2398bcd0b9d8b486e128b3cc7fa8b2fbd448b2b3b548b14d091
  | 6, 16 => 0x9cd90c469cd377889cb9a25d9cb942f79c7c69129c72dba09c47f1cf9c42983d9c1fd63e9bef58269bad39b39babbc029b5bba2e9b5359f29b3cf7039b15a98d9ac624959ac5864e9ab1830d9a31bf729a2b616b9a27acd399e260dd99b870d499a441cc998bef9e9976106099616b469940112499192a4098e0b72c98b027c998528f0b982f81ea9827d4e297fe65b897f5ccdf97f3c1ce97ecbfe197c399a49794ac2a97823fa497435a3496f255d396eee27096e6b50896e24f8d96d4d2e596927a789627672a961cf8d9960d783c95f3f01295e2eafe95c5a19395bac8cd958750899582996e953d6f6795364e06951ed64394de087d94d8488894b632f6
  | 6, 17 => 0xa5b94f76a5acc9a4a582986fa576bdbea5318c66a52872ada4d06b87a4c417fca4c2dd33a4b7e99ba4a36c4da4a2fc0ea49079ffa452691ca438c55aa42dce98a41a42d5a418cd7aa407ccb2a3fcae2ea3df49cfa3d36f6ba3cfb93ba33d214ba31608d1a2f3fccaa2c912e3a2296e7da1dd5275a1c24e42a1a51723a19e1c35a18636fba17d41cea16004b7a14dd941a140033ca132a5d7a1293963a0d85eb5a0c7cc1da0b348b2a0621603a03413a0a0183ca39ff661f89fe6933f9fd143b69fc4d9f39f6f11169f43c0cb9f39b4e59ef1341c9e74fc2c9e4e15489e4d7ea99e2681449de06ec09db8a1379d871a539d8307029d6a91c89d4c7fb09d39506b
  | 6, 18 => 0xae504e77ae4366a8ae3cdfefae34ae4dae2af614ae04030fada22671ad8283e0ad7f6e28ad7234afad42182aad2457efad1d423eace7f924aca9a4b8ac9dad47ac2cd059ac1453bcabfde08eabf30f7aabe3abd8ababd409abaaff7cab8f3514ab58def9ab573643ab313174ab19c12caa81a1faaa75fbc7aa13fb72a9f8235ea9d3d1e1a9c70650a9ba6239a977fd3ea977a90ba95ed8fba95b148da95a261da951a725a9051db6a8adf979a89e5adca8711956a84bb7f4a843cb5fa7c8e381a7b092eaa79ab3aca77686c6a768c23fa739a654a7307625a6d52aeba6bbc524a65ccac5a63f4a15a63f1e18a634c661a62f07f3a62c61f8a5fc5c9ea5cf7ae7
  | 6, 19 => 0xb9151442b8fbdc70b8c47150b8bb9fd1b8b64e2eb85e43d7b8516801b8475316b83aa381b814961fb80c4331b6c2cd79b6b279d7b621f330b5c6826cb5a82bdcb59b2a12b57fac35b54e441cb541a4e0b50402cab4d94be8b4c201a3b434601db4288c4bb4211819b411a2beb41169c4b40233afb3e10e62b3d6df6cb3c55674b33c1df8b257fa2ab244ecf4b219bac1b2124ebfb1c03b10b17c79d8b160db77b160c864b1486500b11bd78cb11a02dfb0f6a822b0a17479b0730c6db05b3e9db05b334ab0444be7b0385554b01e0d86afee1e00afd92149afcbf0c3afc2ded1afb8a286afa6dc3baf80fa51af61b8f3aef82ed8aeec6f69ae9153dfae8f1fab
  | 6, 20 => 0xc2025166c1fe01d2c1ba3796c1b126f8c19003d8c17d6fa5c1310c7bc1277de9c116a717c11248edc0fd5495c0cb215ac0bb2c87c05e98cac05dedf3c04491aac028dbc9c0179124c004c160bfe9737bbfcc8a8ebfc134e0bfae5dcabf85c04abed8b5babecda2d9beb7f29dbe89f898be84e218be7a7eadbe7862b2be3b1d8abdb684acbdb1b0b1bd94bffebd06f532bd034bd8bcf6017fbce6cbeebc8bc9afbc7456bebba1c87bbb8a70eebb7d3c56bb76c4e1bb6fcd32bb6b85adbb5ca26fbb101e5bbaa0a46fba8d30efba3c84e2ba266b08b9c7c4d5b99460f7b98786c3b980c973b961942fb95a1e4db94e35efb93e6478b9365909b91d8561b91d6730
  | 6, 21 => 0xcb496efacb378e94cb2dc7f4caf1b620cae27f8ccaac45f7ca95a120ca3d8506c9f2e19ac9d6b1b3c9c91bbec9bad068c9b6b0f4c9b1b367c9a9ad2ac94d5628c9310c55c91f9c82c91a9927c9031a51c901a4f6c8cb60cfc88b11bdc845a6a2c8207d4ac7beba78c755065fc73eff25c71c0067c70e53e7c701ded4c6f04c88c6e9149cc678e111c6787dd5c63e6243c635d534c5ff9273c5f8d73ec5f46afac5c13631c589f1bcc528e455c51f1541c4e426b3c4df3974c4d29125c4cb78b5c4ad9bd3c4910e21c401cd10c32dd6a7c2e8b7f1c2d53150c2a360bec28c5d31c27ecd8dc272e9f2c263106bc2513094c22a0c9dc21f4490c21db913c2132373
  | 6, 22 => 0xd2f96c3fd2d23f1fd298b849d26ec6b3d2592edbd24d940ad2439f06d226dd32d220bb63d20b71e1d1f1e10ad1ed79cad1d3cd16d1cd673ad17d6ea6d0fb8858d0f03f4fd0bd79bad0b881d7d08163ffd07734cdd07541dfd04cfebed03de2b2d03baa43d01ead67cff27052cff11d8acfdeb70acfdcb2a1cfc52d88cf93c43ccf889f10cf76dbf4cf72278ecf71cc47cf6b22c9cf5af6ddcf3b4a63cf111ce7ceaa59a4ce998a27ce998a1cce41356ece1eca2dcdff8189cdf19643cd61c4fccd59f0d2ccdfc42fccd7ebd0ccc63839cc70004acc5f5e42cc484898cc061cabcbfa72decbc49c77cbc3b7b0cbbbac41cba49ca0cba2d899cb678532cb55b531
  | 6, 23 => 0xdd03c5f4dce196ebdcd3e4d8dcb369b1dcabcd4ddca9b31fdc793d8adc6a5d81dc25864bdc00f706dbd78ba1dbb15cfbdb9fec5fdb8de257db4fc498db48dde9db0a2deadb048190daf6f314dac438cddac41d49dabf4d63da84018eda4b24aeda3ff31dd9bbe9cbd99ba54fd9630f4dd955b764d9445b90d907fe84d8fe3449d884e5abd86e1eafd82649b2d7f77fced7d656b3d7be8f35d76cc3fdd71bb6bad6bb1b90d6907919d657eb36d6499fe0d60c1fbfd5fade14d5b329dfd59e2b62d59a7c89d551f45ed4f83d2ad4f03183d4e57c7bd4a8850ad49ec2bed49876abd48cfd96d436e86ad41a6f33d402c2ddd3d60506d39bf505d382a7cdd3155f1a
  | 6, 24 => 0xe6167ef1e5ebe455e5c3922be5a64622e566364de5558c81e539581be51701ade502bbf1e4bc8a0ae47e4c97e4654e7ce45e402fe45bb7bee45364d0e448af1ce43f73a6e42b0c80e3fd0c76e3f06644e397fa6ae38f0e4ce3518ab6e31ddd61e2ee5abde2d3d2d0e277c38ae26762fde2652eb2e2276629e2152155e1fc6920e1fc2f2ce1d9e775e1b1c4bae1a74b19e16516ffe11a93d2e0ee882ee0dd7310e0d41d67e09369ffe059e523e059d210e001ce13dfd06084dfcf95f8df8baac1df515b79df38932ddf152ffadef109f5dee77c95deddbc76dedc1b47deb8c3eade492c96ddedfabfddec0d24dde9d243ddad425cdd7923c1dd67d2c4dd4c4932
  | 6, 25 => 0xf1a22c90f18d5b7ff18717b8f15ac3a9f0e166c8f0b8a56ff0b5fffef0797df8f06ac3e2f06734e3f042b9e5f03e37f5efe2f4beefb5f2e5efb4f1e1ef9252c2ef67dc0aeef5b577eef3179bee67abb0ee45498bee1a62b9ee13358fedfcd322edbc0d7cedb336d0ed8ea119ed511509ed3bb74ded0954c6ecd077e6eccb6b30ecaa846cec9afd8fec7855a1ec1f739eebe46b07eb9f9a1feb8d51bceb6b44b3eb565726eaf7e454eaecae58ea72c938ea6e532aea5ba9ebea3e0f68ea1d971bea0b07f7e98bb2cbe95d68bbe94e16d1e9081a72e9074a06e8e62ca1e8e07049e8972e48e8588af8e7d74796e7b2a74ce7a3c40ee722d795e6fc7c20e622b627
  | 6, 26 => 0xfa693d0dfa67dc50fa609cedfa5a0bc0fa573388fa37fa84fa309840fa291746f9f7f476f9c131a7f9bffc26f9bed132f9887f08f975acb1f96228a0f93dd217f92c65bcf8e19bbdf88201d0f8647f0df82014aef8023cb3f78b21e0f7884ff4f739dd3df7387d2df6fa3918f6e10af6f6d8b808f69a1429f687bf88f6716bfbf5ffea83f5f0cec9f5d1d7faf598f161f58f72fff58862d2f57474dff5600c49f52a4ceef5224880f51b14e9f4e6385df4817b78f43f499af3fb6e2cf3e55a75f3c2e854f3bf4714f3a5923bf38fb782f3712f5bf35c41f2f3557586f2d21dbdf2ce3195f2b6d471f2b2616ef298efddf29356edf1ee738ef1d5dbaff1b7f760
  | 6, 27 => 0xff6ba98cff518191fefe66e7fef2c93dfed5f561feb65c87fea07d49fe69be3ffe45ff9efdf097ebfdce7e2cfdca6afbfd9df083fd81c26bfd60627cfd06e326fcf7ab09fcebd40efcbf1913fcbc637efcac89b9fca180f0fc840ecbfc210c49fc040205fc010acefbf6ab82fbee546efbd63524fba8e465fba57719fb996650fb992289fb976602fb3e0567fb1b032ffb06c302faff288cfaf51b32fae49008fad41903fac65029fa7d0a8d
  | 7, 0 => 0x1516a88f14459a941441d10513e262de13b639f41392418b138eec7e133ec93f1267293c1231b3c51205328f1194262a1159fa1d10e496b01077a8a9106602d2103cdc951018ec880fbc9d250f695d0e0ed64af80ecd5eda0e5c2def0da119900d2f75e70d05f4860cf015480ce59ba70ca914bb0c76b2fc0c25eeff0c1b94cd0bb355150b7013800b0eb1120afd6fb50af8d9220af36eb50a431c930a25cd230991e7a509877d2409783513092822d108b7744f0898db2b07559ebc06b4170c06872e7705eb305005c2521c0589753c051a8f3104950f4b0335d05c0331cac6032dcdad02f9ec8602166ad301ace7900187f06e01864cf8012c96aa007d1f41
  | 7, 1 => 0x284533b42831e577281591bb275f5cd7273f5b5c26bca99926b622e026336bc0261b6962260f38fd25bb5b1b25b70f9f25613c1524a6134a245ceec924087805227233c0222fe76b2213d53921f0ebfc215b124e20ea5c4720c4fae5209e5cd72029d5db1fc488e51fbf3ceb1fa9b9161eaf7fe91eae09521e93c6141e8c3dc81e494f431df524ff1df000af1dcecf4c1cf1adf31cd42b051ccbac0d1ca835691ca711891c9385c61c92106b1bb6643c1b8f4bc21b6d3fbb1b4255d41af08bae1aa2b16e1a7b2b0c1a5695661a440318192c8ba318c8c97618917f941853bb971847a554183e1ce4180ec87417fcd03216900db916427675162737c915e3d4b9
  | 7, 2 => 0x424ff4a4423a22ba423413594222f01b421717e941c69919417c5d42417ae7e74099c03b4025c3283fd9632a3f60ec4f3f3dbc983f35b1293f1cdd813f04dfb83e4aca613d2bb84f3d0a51123cc225993c7b10013b9a82323b61a5523b1ca3af3af3dad33aca73853a5309ac39e0668239aa4f6c3944644b389872c1387e0451384445143827a0bb377bd1f83751f8ab37328a173731358e36f1a5a3361d65a6358038233490abff3403b3df33e91023337ec64831f2679a3134e2c2313089943119194c3080fa1a2f0475d62d75dee62c68af6a2c3e99652c3e76382ad13d1b2a8fd21f29da1e6829da0b552990cb5d291ab76a28dd9c2128d4763b2852643a
  | 7, 3 => 0x58d31501589810695842f726573206db56a157ec55f1c87255c58c2355766e08557634145522f61054f2807b54e3a072547a39f7546bf62a5450ce9253703605533d603a525eb66252352cbc51ee2b6950fe289c50e1d7ac509f8ca35000a0774fb10b874f19f1474ec2e2d14e7421054e35d1e54d21c7fb4cb02b5b4c7839314c1537f64bfeea934bfbeabe4b72af304ae809a44ac954934a6b23fb4974cb494936bcab492d2ec748ee84d04897f0584877acf848724212482964bd48127b9347eb6a7f477cc7c546fcacb54643e9ca4612bd3145e8cb9b45d333c3444f01da43e0c82343a70ae5432588e84302a3f842f5599f42e6240e42d3c838428b21cf
  | 7, 4 => 0x7303e86571e3c3277188aec3716a9cd3715adeae70fb44c170ef2bd370ddc1fe707b7fa4700464d16f4d6ef16e9dfd1f6e792d746db1ff6c6da31c2e6c5e9d666b4774866b3017626a5b0fde6a52bcf0685c37af680b95b3668c788065ca57fa658297b7651c3178643004e663eb65446365f14963031e1462d4ecdc62b2c1d162ab256d626d1c83618d3a7761808cf7611071396109860a608359ae604a7cce5f0756a45e6a43b55e1f89135dd5aed35dcecf725d9cd1f35d7bfee25cc81bb95c5a75315c2198515bcacda75b592b035b514c7e5ae4d49b5a8e64465a75721d5a208e0a59a8335a5993d6c35967cb1f594a3b1d590cacf058f286a058d32814
  | 7, 5 => 0x9037740290304c02902116718f87e4888f2d6f578f14083e8ead3fb68e6acf1d8e2a20bb8d82a1278d6b11088d39a7d48ccb8b058b84bd408a83e95e8a0508f48996bc8d895c339c88d6f2d8889e64f587baf9a787a302b087487fd9871b58e586bfcae38698f05f84b6c45b848a18c58359c00282f9c1ba82bbbb9e82abe1d9828ebe068238ea118209198081a2966480fcaa6180b9b8ab803bcb2f8030d1097fe1132b7f8e27ad7f54d9f77f2bbddc7dbbec7d7d39355d7c0f957d7bf026e97b0e41a27954cda677cac482772f9f7876e3013076b5581e76a722cb7669dadc75b54b05752be929751bab0f747a4dbf746703d073b74858733f931a730d44c9
  | 7, 6 => 0xa476ff29a3351181a327e087a2e2e095a2b12677a2aa03b5a1d73bcfa0d3c4c3a0adc2dda0037b9c9f7d76959f45250c9ed42a8b9ec7c8b79e9b5ded9e5b2f2f9e5912e49e2619e89dccd3d09dab6f629d0ea2739cebfdea9caae0469c6f54319c6410da9c1c128c9c199a099b9db1279b52b2589af666ed9ae14eec9a9f04b79a2506b999b77e029939dcf6992e20c897ecbfe1979f89d8970f6bfd96e7d77e96db57cd96abc83b9699143c9671863f9653744f965176999643863595ab0d5f95645720953d6b7294be3d4994872291944e0208941ef36593c3db64936a0d269323bdfe92b6ac4592a05ee292a04bcf9274f29591cac90e91229506910464d5
  | 7, 7 => 0xbbb4548dbb5de8c8bb2bea28bac827fbba2c29c7b9dab679b9baf8dcb9839c69b980c973b9053f98b8d9e297b8d139f9b789234bb75a1ce8b686bea0b6391ea9b62f407eb6187b80b5ed3c51b5b49d6ab5784485b4db7870b4c201a3b4845e60b471f52db42a6de6b3603eceb2e011feb28c1e08b268adf2b21f513ab12657a7b0a9ff62b079067cb06d94bcb012768dafedb434ae8fa4d8ae44786daddddfc1ad80d002ad75e7d7ad706c5fad400959ac9dad47ac7711ffaba8a25fab7f5a1aab10a136aaab3a76aa3a4e49a99d71eba8b29241a8341935a833322ba768c23fa6ef264ba6484f7fa64359cda5e5dc81a5d302cca5cc6a95a5364d07a5340f49
  | 7, 8 => 0xd98e9f05d97b307dd942539dd8f816a5d8d10d26d8a0b831d82649b2d70860edd5b44c55d4b5f999d42bc4c1d408d71cd3d3e2c2d38a0882d3787c54d338bdb8d17d6ea6d0b50e4cd066c33bd01d5aded000bef7cff6ae01cfe6d43ccf7715e8cf6c1f26cf6a7bf7ce5e7ad0ce54595fccdc6cc3cc061cabcbb6e569cbb3ce24cb568d31cab885ceca799175c92b194cc82a4e78c8175cd4c7bab9a0c7b12c2ec6101254c423096bc3f04a81c3d7f3c3c35a0575c2f24fb2c2613abdc23b429cc230a661c1c8d6c0c1a1f633c0f9195bc0a412fec05d26d1bff48384bef10c78be791ae2be620e8cbe36b069be058341bdc27d52bc886154bc43619dbbcf0627
  | 7, 9 => 0xefe6df05ef6a2bd1ef58f989ef122e32eea96a0fedd0eb5ced8f8122ed72248eed40a1f4ec5b7c7aec3ba523ec0971e8eb9ce958eb4a2b07eb0adb1cea277359ea04d650e9b8cf3be99917fae8b84214e81d1d0ae7bfd717e7b2a74ce619d1dbe6048775e45bb7bee44a5e60e402c1dee38796e2e3866ba8e2ee5abde2785dd5e1ee8949e1d78511e1783ab4e12b8cdfe0e0bbd7e09d2c09e02e78d6dfdb5145df6f15eddf4b2057de7a6e86dd580b4fdd2587bbdcf9f1a3dc9d757cdc78fcabdc401fcbdc0d6e19dbdfc507dbb15cfbdba5c180db998f2bdb9447c5db223bdadaf1b18fdad25b31da7863c6da4c46c8da48fb0bda367f66da2abff7d9f1e317
  | 7, 10 => 0xfff44b8dfec0f85bfeb76febfeb6cce2fe37bccdfe328cbdfd977f69fd1a758dfcbd4b15fc99186dfc39d8e6fc02cecffbac10ddfb8b4f4cfb2f6e18fb1d0798fb1b032ffa2bdd19f9f85efff9e8aa32f9b18f7af99ccb5ef9008fb6f8984160f80488c7f79daed0f6f535f7f66c1882f5ed84a4f5dbf51af54a70a3f4f920f6f45ded10f43b7c54f42bd9dcf4146c10f3a8a818f2fc33eff29356edf24ca475f23575bcf227652af1ee884af13727ccf108aff1
  | 8, 0 => 0x723afd43711184516ee55b736d7263e76b17b3b8686021f667e36ec26722ad00664a2e4d6608c4136482b4d962a0b64a62125aeb6131850560965ffb57c46348577cc6c65516b86d54f23f9c545907f851f4736e509f8ca34db0844e4d2f3c8a4c034b73492e513d482ffe8147e5621746cd9c5043cfd02241ce5e473f8021933ed092193b6b92a338df6a1e386dc675376a4f69363bc04334bca48e33d72bb93002663c2fd35fd92d54bb612cfda1512ceb381e28f2496d22b3913a212bd5321dad523a1a507ec0194d07b4169f5cd9106602d20f88aeee0eccb7400db6ae630b19a1d30b198ec00a8970e5083842310801277906e4120e0544cdf6020fff7e
  | 8, 1 => 0xd8fc9c9fd64ef1c4d1c37e0ed111535ad0bc3a17cdef7705cc121551cad7f953c82a4e78c73f73a1c5d8bb4ac4782d84c32b106fc1afd6cdc0a2a7aebf75efa6bebd2cbbbe620e8cbcc844cbbb6e9c90bb5f66ffb413c523b259a973b0bd8805aff514e9afabcd08ae96a897adcd0e94abf80939aa6baa8ba8fa3d0ba77db8c7a5ef21d7a4931e34a3091510a156df12a0efe3ce9fb89e4d9a8d182a99d4553f966e67f0956af0e492bd460990c0e845907613238f0950aa8cbedd858c5ba5cf8c0b847c8bc1aa3c8b88cd5c895dd9a1861a5c81857f3777855ede98836cb1a67f2d59fd7d9d06f07a01335f79ff8fe9773a3b4c76b0ffbe76abcfae74b31bd7
  | 8, 2 => 0xff123350fb34fe8ffb2524caf46969daef2e9b0fece046c1eb8687baeb7d2b56ea5d0618ea2f5d06e9e3dfc4e7c6b1e2e2c773d9dc64a835db7c6105db2c04c2da067d68d982c8fb
  | 9, 0 => 0xf61649e1f1170bd8eab44034c0a94172ba47a138b749d50ab158ad0f8302b3d662a89ff75b40b6ca448b58423e51fe3b3ba45360196926bf043aed2d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffafafffffafafffff0f0ccccc0c0ff00ff00ff00ff008888888888888888fffff0f0fffff0f0ff00ff00ff33ff30ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ff33ff33cc00cc00cc00cc0000000f0f00000f0fccffccffcccccccf00ff00ff00ff00ffffffffff00000000ff00fc00ff00fc00ccccc3c3ccccc3c3
  | 0, 2 => 0x55555a5a55555a5a88ff88ff88cc88cc00ff00ff00cc00ccfffff0fffffff0fc00ff00f000cc00c0cccccccccc00cc00ff00f000ff33f333aaaaaaaabbbbbaba
  | 0, 3 => 0xff00ff05ff33ff37fffffaf0fffffaf0aa55aa55aa55aa55fffff0f0ccccc3c3ff00ff03ff33ff33aaffaafaaaeeaaeaaaaaa5a5aaaaa5a5ff00fa00ff00fa00
  | 0, 4 => 0xf0f33333c3c00ff00ff00cc00cfffccffccffccffcccc00cc00cc33cc33ff00fc00ff33fc30fffff0f000000000ccccccccfffffcfc5555555555555555
  | 0, 5 => 0xff00f00fff00f00f3333333333333333ff00ff00ff33ff322222222222222222ffaaf0a0ffbbf0b0cc33cc33cc33cc33ff00ff00fffffff0aaaaaaaaaaffaafa
  | 0, 6 => 0xffffffffaa00aa00ff00ff05ff00ff05fffffff00000000000000f0f33333f3fccffccffccffccffffffffffff00ff009999999999999999cceecceecceeccee
  | 0, 7 => 0xccccc8c8ccccc8c8ffaaffaaffbbffbbaa00aa00aa22aa2200ff00fc00cc00ccfffff0f0fffff2f2ccffccfcccffccfc00000000ffffffffccccccc0ccccccc0
  | 0, 8 => 0xaaaaa0a0aaaaa0a0aaaaaaaa99999999cccccccccc33cc33aaffaaffaaeeaaee00aa00aa008800883333323233333232ff00f000ff33f030dddddddddddddddd
  | 0, 9 => 0xfffffff0fffffff3ff00fc00ff33ff3300ff00fa00cc00c8cccccccfcccccccfffffffff0000030388aa88aa88aa88aaaaaaaaaaaa55aa55dddddcdcdddddcdc
  | 0, 10 => 0xff00ff00ff33fc30ffffffff00000505ff00ff03ff00ff03ffffffffff00f000fffffff0fffffff0fffffaf0fffffaf2cccccdcdcccccdcdff00ff0fff33ff3f
  | 0, 11 => 0xff00ff00cc33cc33fffff0f0ffccf0c0ff00ff00cc00cc0055aa55aa55aa55aa00ff0ff000ff0ff0fffffff0ccccccc0ff00fa00ff33fb33ff00fa00ff33fa32
  | 0, 12 => 0xfffffafa00000000ffffffffff00f00ffffff0f0ff00f00fccccccccccffccfffffffff0ffccffc0cc33cc30cc33cc30ffffffffccccc3c30000050500000505
  | 0, 13 => 0xffff0000ffff0000f0f0f0f0f0f0f0f0ff00ff01ff00ff01ffffffffccccccccfffffcfc00000000ffffffff0000000faaffaafaaaffaafacc88cc88cc88cc88
  | 0, 14 => 0xffffffffffccffcfff00ff00ee00ee000000000033333030ff33ff30ff33ff303300330033003300aaaaaaaabbbbbbbb00000000333333333333323033333230
  | 0, 15 => 0xffffffffff00ff0f00000f0f00000f00fffffffffffffcfc00ff00fa00ff00facccccfcfcccccfcfffffffff00000f0fff00ff00cc00cf00eeeeeeeeeeeeeeee
  | 1, 0 => 0x50f0000050fffccf0c0ffccf0c0ff00ff00ff00fc0033333330333333300000000000000303ffffffffccccc0c000000000333333300000000000ff00fa
  | 1, 1 => 0xff00ff0fff00ff0f0000000055ff50f05555505055555050ffffffffffccffcc00ff0fff00ff0fffccddccddccddccddffaaffaaffaaffaaaa00aa00aa00aa00
  | 1, 2 => 0xfffff3f3fffffcfcfffffcfcfffffcfcff00fc00ccccc0c0ccccc0c000aa00aa00aa00aaffffffffeeeeeeeeffffffff00000f000000000000330033
  | 1, 3 => 0x55555f5f55555f5fffffffff33003300fffff0f088888080ff00ff00ffccffccfffff0f0fffff3f30000000000ff00ff88888888bbbbbbbbffffffffcccccdcd
  | 1, 4 => 0x1111111111111111faf0faf0faf0faf0ffffffff44444444ffffffffdd00dd00ffffffffff00ff0a0000000000330f3f00ff00f000ff00f0cc00cc00ff33ff33
  | 1, 5 => 0x88888a8a88888a8affffffff00000a0aaaaaafafaaaaafaf00000a0a00000a0a444445454444454500000f0000000f00aaaaaaaa88888888fffffcfcffccfccc
  | 1, 6 => 0x55005500550055bbbbbababbbbbaba00000000ff33ff33fffff5f5fffff5f5ffffffffffccffc0fffffafaccccc8c800000303000003033333333300000303
  | 1, 7 => 0xfffffafaeeeeeaeaff00ff0aff00ff0a77777575777775750055055500550555cccccccceeeeeeeeffffffffff00ff05ffffffff0000030faa88aa8aaa88aa8a
  | 1, 8 => 0xffffffffcccccfcf00000c0c00000c0cfffff0fcfffff0fcffaaf0a0ffaaf0a0ddccdcccddccdcccffffffff88888c8cffffffff88888a8a0000000f0033003f
  | 1, 9 => 0xaa00af0faa00af0faa00aa0aaa00aa0accccccccccccccc0ffffffffffccf0c0ffffffff0000050faaffaaffaaffaaff3333333333003300fffff8f8ff88f888
  | 1, 10 => 0xff00fc00ff00fcfffffaf0ccccc8c0fffff2f2fffff2f23333303033333030ffffffffff00fa00ff00f000ff00f000000000000077007700000f0f00ff0fff
  | 1, 11 => 0xffffffffaaaaafafaaaaaaaa00000a0afffff0f0ff00f0000000000000ff00f000ff00ff0000000fffffffffffccfccc88cc88c888cc88c80000000f0000000f
  | 1, 12 => 0xff00ff07ff00ff07ffffffff00000003ff55ff55ff55ff555500550055005500cccccccccccccccf3333303033003000ff00ff00ffaaffaa3333333233333332
  | 1, 13 => 0xff00f800ff00f8ffffffffccccccc0aa00af00aa00af003333333333333330ff00f800ff00f800aaaaaaaaaa00aa0affffffff0000000588cc88cc88cc88cc
  | 1, 14 => 0x3300330033003300000f0f00330f3f00ff00ff00ff00fcfffffff0fffffcf0fffffafaff00fa002233223322332233ffffffff55005500ddccddccddccddcc
  | 1, 15 => 0xffffffffaa00af0f00ff00ff00ff00f0000000000033003fffffffffcc00cf0fffffffff00000c0c5555555544444444ffffffff00cc00ccffffffff00000f0a
  | 2, 0 => 0x444444444444444400000f0f00000c0c0000000033333f3fccccccccffccffccfffff0f0cc00c000ffaafaaaffaafaaaffccfcccffccfcccfffff0f033003000
  | 2, 1 => 0xcccccccc00000c0c00ff00ff00ee00eeff00ff00ff22ff22fffffcf0fffffcf0ffffffffcc88cc88aaaaaaaaaa00aa00000000000055005500ff00ff33ff33ff
  | 2, 2 => 0xffffffff00000f0cfffffffffffffff0dd00dd00dd00dd00ffffffff00000707fffffffaffccffc80000000033ff33ff5500550555005505ffffffff00000a00
  | 2, 3 => 0xaaaaaaaaaa88aa88ffffffffff88ff88ffffffffff00fc00ffffffffaa88aa8888008a0a88008a0a0000000000ff0fffccccc8c0ccccc8c0ccccc0c0ccffc0f0
  | 2, 4 => 0xffff0000ffff2222fffffffffffffefeffffffffff44ff44ffffffffff55ff555555555555005500fffffffaccccccc8ffffffffeecceeccffffffffffaaffaa
  | 2, 5 => 0xfffff0fffffff0fffffffcfc00000c0c88888c8c88888c8cfffff0f044444040000000000000000fffffffff00000e0effffffffcc00cc00ddddddddddccddcc
  | 2, 6 => 0x55ff50f055ff50f0fffffffafffffffaaaaaaaa0aaaaaaa0333337373333373700000000330033005544554455445544ff00ff0000000f00fffff0f0ff88f080
  | 2, 7 => 0xffffffffcc00cf00333333333333303000ff03ff00ff03ffffffffffccccc8c8aaaaaaaa88888a8a00cc00cc00cc00cc0000000011111111aaffa0f0aaffa0f0
  | 2, 8 => 0xffffffff88888f8fffffffffcccccece00000000bbbbbbbb00ff05ff00ff05fffffff0f0eecce0c0ff00f000cc00c000fffff0f0aaaaa0a0ffccffcfffccffcf
  | 2, 9 => 0xffffaa00ffffaa2200000000fffff0ffffffffffddccddcc00000f0a00000f0afffff0f0aa00a000ff00fe00ff00fe00ff00ff00ff00ff030000000011331133
  | 2, 10 => 0x22222222ffffffffcccccfccfffffafa00000a0affffffffaa00af00cccccdcfcccccdcffffffefeffccfeccfffffff000000f000000050533333737
  | 2, 11 => 0xffffffffff00f500ffffffffcccccccfffffffff88888888000000007777707055ff55f555ff55f50000000000ff00fcffffffffaa00a0000000000000330030
  | 2, 12 => 0x55ff55ff55ff55ffffffffffff00ff03fffff5f5ff00f5000000000077777777ffffffff55005000fffff0f055005000ffffffff000008080000000033333232
  | 2, 13 => 0x3322332233223322aa00aa00bb33bb33ff00ff00ff33ff3fffffffff00000101ffffffffff00ff0c00000000fffff5f5ff00fa00ee00ea00ffffffff55445544
  | 2, 14 => 0xcccccccccccccfcfcccccccdcccccccdccccccc8ccccccc8fffffcfceecceccccccccececccccecefffff0fafffff0fa0033003000330030aaaaa0a088888080
  | 2, 15 => 0xff00fa00cc00c800fffff3f0fffff3f0ffffffffaa00aa0a0000030300330333ffffffffee00ee00ffffffffffeeffee0000000055ff55ffaabbaabaaabbaaba
  | 3, 0 => 0xfffffaf0eecceac0fffffefefffffefefffffffffffffffc0000000000330333fffffff0ff88ff8000000000aaffaafffffffafafffff8f80000030f0000030f
  | 3, 1 => 0xfffffffcfffffffc88888f8f88888f8fff00ff00ff11ff11cc00cc0ccc00cc0cff00ff00ff00ff0fffffffffcc00cc0cfffff0f000cc00c03333333f3333333f
  | 3, 2 => 0xaaaaaaafaaaaaaaffffffff8fffffff80000000033ff30f000ff00fe00ff00fe0000000f3333333f00000000ccffccffccccccccccffccfcfffffafaffccfac8
  | 3, 3 => 0xffaaffa0ffaaffa0aaeeaaeeaaeeaaeefffffffefffffffeffeeffeeffeeffeeffeefcecffeefcec5555545455555454ffaaffafffaaffafeeeeececeeeeecec
  | 3, 4 => 0xfffffafaffaafaaaff22ff22ff22ff22f0f0f0f0f2f2f2f20000010100000101ffccffc0ffccffc0fffff0f0ffaaf0a0fffffefcfffffefc00550f5f00550f5f
  | 3, 5 => 0xffaaffaaeeaaeeaaffeeffeaffeeffeafffffefafffffefafffffffffffffffaaaaaa8a8aaaaa8a8eeeeefefeeeeefefbbaabbaabbaabbaaffaaffaaff88ff88
  | 3, 6 => 0xffaafeaaffaafeaa00000003000000030000000000cc00ccfffff0f5fffff0f5ffaafca8ffaafca8eeeeeaeaeeeeeaeaeeaaeeaaeeaaeeaaff88ff88ff88ff88
  | 3, 7 => 0xff55f050ff55f050cc00cf0fcc00cf0faaaaafaaaaaaafaa00000f0c00000f0cfffffffffffffcf0ffaaffa8ffaaffa80000070700000707fffff5f0fffff5f0
  | 3, 8 => 0xfffffafafffffaf0fffff0f0eeeee0e0fffff8f8fffff8f8ff00f500ff00f500aa88aa88aa88aa88ccffc0f0ccffc0f05555555055555550ff44ff44ff44ff44
  | 3, 9 => 0xe0e00000e0e001100110011001100ee00ee00ee00eefffffffffffff8f800550050005500500000000000aa00aaeeeee0e0eeeee0e0eecceecceecceecc
  | 3, 10 => 0x55005000550050000055005f0055005f1111101011111010aa00a000aa00a000ffffffffffaafaaaaaaaaeaeaaaaaeae0000000500000005ffeefeeeffeefeee
  | 3, 11 => 0xaa00a000aa00a000000a0000000a00aaaaa0aaaaaaa0aaffeeffecffeeffecff55ff50ff55ff50ffaaffaacc88cc88cc00cf00cc00cf00ffffffffeeeeeaea
  | 3, 12 => 0xeeeeeeeeeeaaeeaaffffffffffaaffa0fffffef0fffffef0ddddd0d0ddddd0d0fffffaf8fffffaf8ff00ff0cff00ff0caaaaaaaaaaaaaaa0fffffffffffffaf0
  | 3, 13 => 0xfffffcfcfffffcf0ffeef0e0ffeef0e0aaaaababaaaaababcccccfcccccccfccffffffffeeaaeeaaeeeeeeeeeecceeccee00ee00ee00ee00ffeefaeaffeefaea
  | 3, 14 => 0x50f050f050f050fffffaa00ffffaa00fffff4f4fffff4f4ffeeffe0ffeeffe00000080800000808ffffffffeeeeecec
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe014020040186c020040183c00044018043415405060021940506002174018002c1540a004001340183c24004018441c0040183c0210407838000d401830000b40502410004038180a0440180802004
  | 4, 0, 1 => 0x18080210401800581541583c0200401888540040301402104018a4022840280400274008004c0d401894480040188c020040380c081541101410004030144200401810401540187c0200405078021d4
  | 4, 0, 2 => 0x70002a0d40183c7000401838001341b80c021d4018805c154050d8021941a8bc020040381408344198002a0d401808000441900c0a314018c00015407804400d4050bc022040183c002e4018b402004
  | 4, 0, 3 => 0x2804203440288400344190bc020040183c802040183c7e004018f8023d41900c021d41901402194018a800394190140217401804003c405020000b41d83c02004018e8001540282000394050a8000d4
  | 4, 0, 4 => 0x3014902040383c0247401814180040183c800040181402464018148a0040180488434008802a0d40183c1c2040301400424019041c00407804000d4050bc0200401814480040500c021d40501402194
  | 4, 0, 5 => 0x183840154019380200403818080b4018cc40154050141020401804004d40183c1c004050bc9800407800080d425814100040183c660040180094154018140249406000160d4019004015401004000d4
  | 4, 0, 6 => 0x19000015405154100042a0bc02004050bc002e4030149000429904020042903c020040500c3a2e405014322e40180400264018880a31403014a2004019401c0040f03c0200427904020040500c54204
  | 4, 0, 7 => 0x5004b80d4038183004401888021d405014620d4110140219405004405b40183c022042d01c0a0440196402004050bc70004018081c0040196002004038048e1540195c020042b014021941901410004
  | 4, 0, 8 => 0x18080220432814020040183cc8004050043a0d43181c0a0440500c620b40500cc4004308141000403014086040197c020040181462394050147e194039780a044000102a0d4110bc0200403818ba044
  | 4, 0, 9 => 0x36014021943581410004350bc020040380c1e04401804d21540183cd00040183c0820405004320b4050042e0b40183c0200417804003943381402194000b82a0d4018043a3940280432394330bc02004
  | 4, 0, 10 => 0x5014a2194360bc0200402830000d43600c021d4
  | 5, 0, 0 => 0x5004007c06a8180a7b008014f479008001aa32029e0080d53b80c0a0100280c0c76008014a65e0280400a05008001a7550500ce80039a80c1e013900140e0302810e2a00038180a0440500c0a003828000602008010de0f3703800a0a019b402005
  | 5, 0, 1 => 0x181830010028280686070814d8034280440a0a01801080b503014020041aa080a01100354f4051f8001aa0a038140217501814020040a828120017035406050080100a6f370cc401553600c02000aa9fc0a01001f9464030480440a7d03004000b5
  | 5, 0, 2 => 0x500c026949aa48060100055414030c00084a6c01814662052a014002e06aa440a0017035406010002d20a0a01a3c700050181402004728180a0100235414180091cc0a8c01814082050501c0a010ca828a6011022d4d80302a2800a0a4480510875
  | 5, 0, 3 => 0x5014029f302a780605008814fe030280400a034e804000b501a7002004d2a300e03028115360500800eaa9602a50009a5019780a010029bcdc0e100554060500264e2a98018140200502804000d4ba8c80e012382d52c9502a5000a8c00800160d5
  | 5, 0, 4 => 0x500c0a0800280c0200058d140003078000884b018240200501818000405aa8c0605008014d8030292040a030280400a2536174002e06a8780c0500801406290080134a0a0f00400a153600c0aa00029b00a6800035406053200440a6c02810400d5
  | 5, 0, 5 => 0x500d12012e280c1e0100055414031b00510a32018147020552814020006a80c02000aa4d41405288001aa0a01814021d505225102e06a8283c011002d4d807028101aa4b01814002e55200c0a01102828de6e150814f425070001aa0302804509a5
  | 5, 0, 6 => 0x500c0a69172ab80a0156ab14d805001cc1aa0a01824022050501402ab06a83c0a01000354060f00880e2a6c4780400aa54900cec0154a8280a2f008014fe010002c1aaa801815280050500c08a705a9a806010002d40a001703534a0a37a98021d5
  | 5, 0, 7 => 0x192d00a0146aacc0a0100035518030280058a0a049ec000d55900c0a001728c8060526001414094a00162a05000b9600d5018142201002a4406050088141405578b81aa0a4b250400b53600c0a0042280c0200059d546418008001aa6c019d802205
  | 5, 0, 8 => 0x3180c0a0100280c0a21001c5572030280400a8201804400b50180488000aa8280a015c03540a01000d0eaa6c018600220503014002e06a8280688172dd4140500ad81aa07030147e00501804000b5aaa580c5d00801406290280400a920197402a95
  | 5, 0, 9 => 0x52580a0800282806056188158405008001aa7d0321402005050805c0b06a9b00a001603558205008001aa030280400c05051bcdc1d1729b17e0302811414be00a201aa0a028057a0d50500c02885e2a58bc0500801406055d800e2aba018d802005
  | 5, 0, 10 => 0x1b814022006ab2c3c0500801414031b0005ca05070001a715379b880000aa8280601651f158e030280400a03028805cc956400c0a01002b1c0a7b003194d8030208016a4f0183c0200505314020050a9e988050080152a030280440a560181402205
  | 5, 0, 11 => 0x501d880144282806052600159605008010ea7d030141c0051900c0a3f1028280e01239f141418008001aa0500801a00d50500ca20005a8280a0167b394640302b3440a6c0380c080b566014020006a9e80a7b003194060500840e2a0a1b004400d5
  | 5, 0, 12 => 0x460141c0006a879ac0500801414d502801a8a56018d8020051900c1e01002b4c0605008814a6066900400a0302838009050500c0a2021282806890087558e010002c1aa8c01814402e50183c020005a9b00601001f14060500801a2a0a01804d2885
  | 5, 0, 13 => 0x2e804000d38a814020006b714060500801b6a0a26000160d501818002e05a82806015b02d4de0f3700440a03008002aa151900c4a0e102b680605008814d805100b81aa0a028059e2050500cd2d905a9a9a4010036141403000b9aea03008008e155
  | 5, 0, 14 => 0x501402000ca82802ad05ab14060f3c00400a0300880161553600c002c05a8280e0500b3d4b4030280008a031980016715018141c001a28280605003814145300800b6aae028005c0d51901402ce06a94c060f008015be0500b781aa076e81402475
  | 5, 0, 15 => 0x1838000b38a9f4bc05008014d8d200801b0a0a01b9c020050080016db06ab98060500801414360091cc0a3201b9402e453600c0a510028c8060571801414032a8005ca0a01804001d501814002e71280dc201002694fa062e80400a0a03814a2475
  | 5, 1, 0 => 0x4b0180a011029b00600020554640302801d8a370280400cf50500c02002da82806eb008815185d008001aa3202805d40d5018141c003aa80cbc05090015d2030280400a3203860024751b80c022005a8280a08002c54065d0080120a0a0380c0ae85
  | 5, 1, 1 => 0x500c0a207928283c18008814d8536900440a0a01b95e0e457880c0af01028c8002e058354140300801dea032e8040034501b740a78022bb80a01000354d8030292000a0303174000451901c0a014fa8291e01003b54d8031800016aa80181402205
  | 5, 1, 2 => 0x3601402ad56282806361f8014d803100b816a4b02804000d505015e02006a828060e103dd4de5f3700400aba01814020050181402007b28280a01670354065e0280008a6c19800160d503818020005a9b00601003d55e8060280400af301814002e5
  | 5, 1, 3 => 0x3d014f00406a80006000205501405009a41aa6c07000160d50197402003aa80c0a01003f55f805008001aa320181402af50002806012e2028020005a1d5f605008801aa03078040071500028060518a1b00605203e95f2010002c1aaf80181402005
  | 5, 1, 4 => 0x523c02ce552b1c0a0e000354f403028805ca3201804d20b505005949306a82802885b8354060f0283800a0380014002e501814020009aa58060f00801464030280084aff0181402005190140247302ac80a01000354146f370c416a320180400fe5
  | 5, 1, 5 => 0x2804400d38a9b0065d020814ac030280400a0302804410553783cdc6400280c0b04001c5407030280440a6c018e8000b52a004000b06aa4402000583540a01000541aa8c0183c0200519014020067a82a040144035414038083840a030480400715
  | 5, 1, 6 => 0x3601c065d0229b00a010021d414030c14400a0a1b004000d505431a4011028280e8f00a214d8070186008b0b02804000d52d00c0a0017280c0a01854254d80f008001aa0300802107151900c0a4083ab1c0a0100419518031283840a630181400045
  | 5, 1, 7 => 0x88014020006ab1cba010003558e0302c3c00a03079740200501a24028838a82806051021158e030280008a6c01804010e501c34020038a92c06010002d414037808016a030280400b050500c02ce05a8280a7b57b194fa060280440a0a4780440aa5
  | 5, 1, 8 => 0x36024020006a82806013482d4fe0500b381aa6c018005c155000280a010ba44c0605008014f418008001aa0a018140042546014022006a814020006c49406051c000e2a0a028048e6050514da4004228280a0188835414380002c1aa030280440905
  | 5, 1, 9 => 0x18180a6800282802006b835406060281040a0a0280400cf50002806010ea0280a018d83540605000ba34a0a02c64000d501814031800282802af058354000a028043291702804000d54b3740a94002c59ba05000b94d80302c5440b140181402005
  | 5, 1, 10 => 0x3600cba0016280cbc05000b94d801004201aadd0280400d850003c020006a4780a010003540c010002c1aa00050bc0200405250000b58ac740a01000354de0f3700400af3018147e00501818ba0017280c0a01100d163805008001aab201804000b5
  | 5, 1, 11 => 0x9200c0a0191a9b00605021814fe0500ba81aa6f079b8d00056e814002e06a9680e05008014de0f3701040a7f02804400d53500c0a0110281c0c050700153c03028805cb2201814020053f80c0a00172c840a010003540e030301408b2001814031f5
  | 5, 1, 12 => 0x500c02693e2ca40200058354060500880eaa320181650205018180a0039a9b112014403564e0f3700400a3b028040071505154020006a8c80601000554d4536900400a6c01815e0205930180a0100280c0220059c54fa030780400b250181402205
  | 5, 1, 13 => 0x3601402af06a9b00a009683540eb2028048ea0396014022053600c0a0134a82800e80583541403048805caa801814020056e814020095a94c06010005540003000b82a92a02804000d529b740a011028280601101f1406250780400a6c028e0000d5
  | 5, 1, 14 => 0x3818ba0100280c0c05000b1406051080400a03980140200501814802038a80c0a3f001c5518030088016a0a97a3c0200503818300100282806018882d4143f0002c1aa5401814402e597014020006a80cf001000554060200800e2a0a0f34802205
  | 5, 1, 15 => 0x500c0a409929b002200583541418008010ea0a01b9402ca5361bcdc010ea81cbc0500801406052080400a6301814002e53600cba201729fc07310080141405780001aa0a02ad85c0d50501c8e2e05abcc0a01000354d80300a216eacb0181402005
  | 5, 2, 0 => 0x6b00c0a0100280c0a20172694141e4780400a3201814008450534802206c28280e360091d55c010002c1aa0a02804324750500c0a5110280c02000a90d4f40500b381aa0a04a50000d51923c020055282a6cd200cd541405004d01aa030780401335
  | 5, 2, 1 => 0x501c033505ac59ba05668014d879008001aa6c01814407350506002006c282806010ea214f4030480400ac702804400d50183c0a0110280c1e00021c5406053200120a8c0181480205050066e2005a9b0063600801406dd000b816ac701814002e5
  | 5, 2, 2 => 0x50bc02006c280c7c0f00801566030280440a03008002a7153d01402ea06a9b00a40100354d8051f8001aa6c47838000d53180c0a3800282830001703558e0500cec1aa0a4780400875050cc013a06a8c80618008814060500aa672a0a0381403385
  | 5, 2, 3 => 0x3181c0a01002cfc0a01000354d80300801aeac1028055e0d53600c0a009f2828063628801414530c00440a0a008027a0d50181402286e28c83c0500881564030283800a7a02806760d59e014020006a80c52010037140c0500800c0a0303014402e5
  | 5, 2, 4 => 0x500d6c2e05aa580601000554060f6900400a0a4780400aa52d014020006a9e8068900a2146403028114ea06028055a00503014020058a80e86050080140606a103800a7a000b8160d5030141c0006a8140200648354f5410280400a0a01d001c005
  | 5, 2, 5 => 0x3d00c0a0157a81c0c0500aa54d8030783800a0a018e8013a56600c0a0110280cbc25070014640300800f8a0302804009054600c02000aa80c0a0e101c5414030280108a324b015282056380c0a0157a9e806051c00141401005101aa0302a8000715
  | 5, 2, 6 => 0x5900cba0100280c0a010052168e030280400b4602804000d5638180a010029bc1e6e090014d801000541aab20186002005051ec000b63282806258a88140605008828ab162f014020050500c300110280c0a01103414ee05008001aa6c0195402005
  | 5, 2, 7 => 0x4600c0a0e102b4c3001000354f4030088016b2001816142e53d0180a0100292d2c054a001414071f91c16a0aa5004000d5038180a011029b00749008014148f1c0001aa062e804000d519014402e06a80c0a01000d14de6e000582aa05008001b1a5
  | 5, 2, 8 => 0x1974022038a8283c01442dd4060500881b8a6f079b8000453f814020006a80da40e001c54d4030280400a5e02804000d5a680c0af010280c0a64000b940ef3028048ea7a02804014c53d014020067a9b006401002d4074b028005ca03030cc000b5
  | 5, 2, 9 => 0x2d00c020005a9e806790080169e0f3700400a000183c1c00425814002e06a80c0c0e0002d464d200801b0a05008001b4e50181402003aa8280ace170354060f0080152a6c02838400d51900c0a51002b1c06790080141405008810eaa302804000d5
  | 5, 2, 10 => 0x50780b53002d480605008014060f0080040b5102804000d5050607e0006a9b0a6070281141409008801aaf101814402e53d00c0a3f00280c0a01005414d8030012816a0307804003d500004001506a1a802000583569a030280440a0a01804007c5
  | 5, 2, 11 => 0x5348020043aa580a01000d14fe8f0080154a3229b48022055400c0a000228c8060500ad94060520000e2a0a038608e2e53e80c02000aad540a01000354a805008801aa9102804400d54600cba01102bb80a38000356a805008001aa6f3701040155
  | 5, 2, 12 => 0xac814020006a9e80625070014640500ab558a6301d080200531814020006a8c806201702d4060500802b0a6c2e804400d537894dc2400281c0a01239c54060f00802aea6c69038000d505016a60043ad580a010003546e05008010ea070183c02005
  | 5, 2, 13 => 0x1978020005a9580a0110035414d200801b0a6c0183800a15ae804000b06aa540605000b94ac03028005ca0302804015c52580c0a011028280605288014140500d6c1aa0a01814a20453600c662005a829680500ab5406060780400a0302804015a5
  | 5, 2, 14 => 0x1b814002e06ab7402000583558e05008001aa0a0181402ab505016320043a80c1e0500801414051c0801aa0a03860033554600c0a4000292c0a94002c540a011003534a0302804e55750501c0247a229fc06010002d5f2030088016b5e0181402005
  | 5, 2, 15 => 0x3600c0a004caac806050088141403029a5b2a0a01824f600536014800006a80c0c09008016c6030280440a0a4b25000d754601c0a0123a80ec405008816c205008001aa03028040160501814002e582d7c0605008814d8030708016a6f07a9802005
  | 5, 3, 0 => 0x501e940123a80c0a38002694148900d9c1ab6601954020050500cd22e05a80c0a33001c56ca030280440a05008001b64503014022006a8280a47171814068500800e2a0a02a5040b1505014980006a828f0040583541403028056ca6f3700058155
  | 5, 3, 1 => 0x181ad2010028140004069c54de0f370005ca32028040087505258aa94002829a438000356d0030280440a0a028019e2e56981c300123aafc060500aa563a09008001aa5401804400b50501402ad56280c0a011005546e8900a201aa030300401085
  | 5, 3, 2 => 0x3e8180a000229e91e01002a94ac050091cc0a0a018d802205379b860000aa814020006da9464031480400a8c02848000d53180c020005a80c0c8900a215fe05008019eb2902804400d53600c1e01102828a62f0080140a010036c1aa030284800905
  | 5, 3, 3 => 0x500c03675ba80ca0050080141403008756ea0a01814021752d00c0a0e00280eda05008016d8030280400a0a01806b60b5b5814020006a8280a019a981464030280450a0303014700053e81402001a28280638002854060510800eaa3237814dc315
  | 5, 3, 4 => 0x5400c1201002a580c0900801414070c0fc8ea0302804016e536214020006a8280a3f1003558e030080016a6c018cc001550500c702005a80c0a00022414060f2080400a0a01814021951b80c02885ba828aa001703546409008001aa0a448059e885
  | 5, 3, 5 => 0x5400c0a0017280c1e0100035530030294400a6c028cc000d53600c120110281c0c05008014fedd0280400a0a018bc020051b9bcdc010eaa300a00020354de6e100b82aa6c0181442005019d8020038a80c0a01104494d80302802dea0a43038000d5
  | 5, 3, 6 => 0x500c980005a814c801000354d803070002aa030280192d454f014020006a80c3001001c5406050001068af902804000d5a5814020006a82806011035d406890780400a6c01900000b50181402103aa9b0065d200816400500c281aa070301403705
  | 5, 3, 7 => 0x2b00c0a3f002800060f008810140302ad858b1e0181402205052d0028d05a8c8060500b39406010002ec8a0303004400b505014020043ab7c060500b794140307002e2a032e80400715b300c0a0100292c06550080163a030280440a030280400dc5
  | 5, 3, 8 => 0x1800080b38a8c80a380003543c0500800e2add478140200501b740a20172968065d008014d8030280420a0ab900400a15018147e004d28c912014403555c05008801aa0a12838400d51900c0af010280c0acd002694d8070091c16a6c0180441085
  | 5, 3, 9 => 0x5024020006aca406011002d6e8030280400a00018cc001541900c0a0134a80c0a00021d541e0100034e2a030080016db50500caa01102a6c060f008014000a02820008f101b9402e453500c0a4c002be00a01000354065e0283800a0a02dcc080d5
  | 5, 3, 10 => 0x1804001509a82806e81002d414051f91cc0a3202a5000b153d01c0a0123a80c0c052008140606028fc00a6c01814740052a014020006a8c8060500ba94d876008001aa0a2aa5000b150539402e406abc40a01100354640500abc1aa0a02dd4000d5
  | 5, 3, 11 => 0x3600c0b770028280e037402d4d8030293000a6f1f1b8023d5191bcdc010ea9e80a2017035504010002c1aa0a018fc400b57f814020006a9b03001000354141e02800e0a000183800154018080a010028c80601442dd40601002a42aa0a01816ec005
  | 5, 3, 12 => 0x4a814020006ade8060500c7d4ac05008001aa032f174020050501da4019aa80c020010055496030280400a0a01815e020501814002ebca8001403150011e6030280440a6f079b88020536014080d5628c80220058354060f0080120a0a0181403785
  | 5, 3, 13 => 0x501402af06adec0a0100035414016702c1aa0a029ec40c650500c0a0134aa451e01002a94fa06028005ca0a478005caa57e00c0a0100281c0601000554c6030283800a7a6e814020050500c1294102814002e64835464031b00400a6c00010160d5
  | 5, 3, 14 => 0x500c66209d2b1c0b0f00035464037080400a03028005c905af00c0a4c002829a44c0036158e05000101aab201814020050500c02883e28c80a3f0003540606008002aa0307814000450280400b006a9e806053c01146405668001aa0302804017c5
  | 5, 3, 15 => 0x501402193028280269058354640300801aeab201dfc02005054d9880144282afc050035141405001081aa030780400755be81402ce06a8291e18008015e2030088016a0a01860402e51901c0a47172a300a001703558e030283800a0a0180510b75
  | 5, 4, 0 => 0x501c029f05a9e80a0156ab14a6d200800e2a03030141c20501814022064a9b0060f0080140eb20181408a0300800161353180cba010028c84a0e0003541403008827aada02804000d501814002e1a29bc0a6e120015a605008001aa0a379b8021d5
  | 5, 4, 1 => 0x4900c1e0100294cb4d20080141405003a01aa3201954020050525812941028c80e0500cd5414030088288abf018140370500800161506a8280a40838354fe05000b81aa0a01816a60053500c0a001728280636008014b4030280440a0a6900401805
  | 5, 4, 2 => 0x3f80c0a016728dc0200058354152f0088142b8301814020053d00c300100294dba05000b941403000b8f8a0a97804d2a150501c120123a828060500c454de0f3703840ac70197402005018140220c12e040c05008014d80500b381aa5601804000b5
  | 5, 4, 3 => 0x3601c300123a8180a01102354d403028e000a6f370048843501819a40e00280c0a0110469406050080308a0a0180400d758b3740a01102aa00a01000355240500aa41aa6c01974800053600c02200aa82806015782d4a807028048ea0a75804000d5
  | 5, 4, 4 => 0x36014033b06ab4c06180088157e030301408a0a028059eac5050048e0b30280014010016d0f41e0280400a32018156c2e59e0147e0006a81c0a01000d140003078040086c0397402475038180a00022828074a008814b4036900400a030317402205
  | 5, 4, 5 => 0x1804001506a94dba051c0014d8001702c1aadd02804400d52b01c0a0123a82802006782d70a5e0280400a032e800087153f80c0a017529fe6201000354de053711400a0a07001ee0d53f80c0a0110280cbc05008816ba05008801aa0a01800840b5
  | 5, 4, 6 => 0xa00c02000aa80c0c0520001414032041c16b8701814020052a34802006c2a940a0110035414d2000b9b0a0a02944400d5c30180a01002bc40a010003541407028066ea03448040015519014f6006329e92c054a00140e050091d34a0a0195402005
  | 5, 4, 7 => 0x37814dc0123280dba051c001415360c0048ea0703014024750183c1c0038acb806050080141405006201aa06028040075501814c89400282806181f8814f409008001aa32038147e47563814002e06a8280605558b940003008802a80a028055ace5
  | 5, 4, 8 => 0x5400c020005aa580c010002d4d8036903840a6c01814004254900c02a905ac0c0a01000354a8536900440ad303814024750514da4201729b00a012398140e060280510a5601814a20050501c028850a9bc1e6e2000141501070001aa0a038148e425
  | 5, 4, 9 => 0x36017180006a9e8060500b3941405568b958a6c0280400cf51900f160100280c0a780226951825070001aa0a690e000d85c5014020006a9b0ba00020354c6030280440a03c4804000b53600c026905a814020006c15406250700120a05008001b795
  | 5, 4, 10 => 0x500c7e003e29bcdc401005541405002101aa036e804400b56380c0a01102b1c0a01578354f4051c0001aa0a0182400d453600f1a010029e91201440356ba030088016a0a17b48020055700c020005abd00c5d008014060200800eaa0aa0038000d5
  | 5, 4, 11 => 0x5014038e56280c0c05198014d8034783800a0307804008853d01402af06a80c0a001734158e030280676a0a29b48702057d804000b06a814020006a414d8070301408a6f029b8024953600c040100280c0c8500801414052891cc0a030780400475
  | 5, 4, 12 => 0x38180a0017281402001a03540c05000101aa950181528005c800c0a010029e8060500ced68e05008001aa0a01814982053d14da401002a740a01000354c6036900400ab201814000453d00c0a0175282830011003571e5e0280400aa501804400b5
  | 5, 4, 13 => 0x4f014002e06adf40a010003541403690e040a0a018156c4252d00c0a010029e8022005835406dd028fc00b1d01824022053783cdc330029bcdc00250554f403000b816a0a03860029f501b740acd00280c0b91008014140700ce016a0a29b4898005
  | 5, 4, 14 => 0x4600c0a121028280601006514020005834e2a6c0183c00045639e4020006a828020045b61406010002e0aa03028040193505014002e43a8280a04538354d405008001aa56018600200501814002e6e280c0a68001c540605000bb24a030281040715
  | 5, 4, 15 => 0x30280401955
  | 6, 0, 0 => 0x380c0c05008018640344814002e60002a5e010028541403cc004000b60500c0a01cb801a9a6f029b802206000283c8900a214152f00800160d6051ec0200058358159601814020061900c0a00170358f49602804000d605014002e05835814534b015280061901c06051f8018006f079b81c005
  | 6, 0, 1 => 0x6981c0605008018159902804000d63600d1e05008018000302804011a53600c0a01001819045301814020063783cdc0100081801166e814020050501c0605001099e26f029b8402e6001b006010005541407028048e606050780605008018d86f37000940b6054d80618008018de0f37004003d6
  | 6, 0, 2 => 0x1900c0a01004ad8140302804008760500c0af010391814e502804000d600028074a0080141453038147e00637814dc40001c58000303174020050500d1e010700181403cd814020060500c0a01106699186f2e9b8022061914c0605008818140701804400b605015a401000358003201814402e5
  | 6, 0, 3 => 0x3783cdc010055d8158f01814022060000cbc050080141403028005d6f69481c0605008018140300e78000b6056740605008018015d02804000d53600c0a01568018d8030280400b161900c0a78008818d80302838000d60034c06180080141403ce014000460500c4a052000181453028005c0d6
  | 6, 0, 4 => 0x525806050035181403028055a6060563ca6d200801814050091c1aac63618c060500801814071281402476003740a0100035414030280401a060500f3e05008019dc530181402006000280a01004dd4646f370805c0b63614c0605000118007f01814020053600d120507001814053c0005c0d6
  | 6, 0, 5 => 0x7c9bcdc011002d86403d1014020069000c0a01004298140500a201aac6052580618008018140302944006060500c1201000358d80302804010660500c0a01003618140302804d20b619014020006a698640500800400d6001b0060507081415a10f014020063f9e80a01000358d86f370cc400b6
  | 6, 0, 6 => 0x3783c0a6e00801b0a320181402006018140200239c58a80302804000d64880c0a01000359186f029b88000637814dc013955d9246c01804000b605004000b9d0358146f53004400b60500d1205ba8018140344824020060500400470583586403028041c206192d00605008818d8070181402a96
  | 6, 0, 7 => 0x8b00c0a01002698000a018607e005000280609008814d86f37038400b62a00d1205008018140500a7c400d60500400880583598e6c01814020060514c0a3800035814010002d420d60501c060500b918645301b4802006000280a78020354640702804000d6000000601000550d8053d804000d6
  | 6, 0, 8 => 0x500c0a0100691814034301402206361bc0a6e00265815a302804000d61900c0a014a0818d8070181402206050140200670358f48f02804000d6001500605008814d8032e804000d605004000b06b61864034480400886052583c0500801806dd1281402006018140200441c58148902804400d6
  | 6, 0, 9 => 0x378174a01001c58140344805100d6001b006d2070014d8030080016936000280e012382d414d501814002e60501c3c18008018140302a28020060501c0625070018005429b480200500028a6d2000b96423701814020069e01c06051f801a2c32018159a00605004000b06aa98d8034497402006
  | 6, 0, 10 => 0x514da4780080180605008001a9a60056406050080151803028040047637814dc011005581405000b9a80d67880c0a01000818f4030280400c660018c060500801414036201402206001b0065d0088141403028cc0220637814dc33001c58d80303014022063d01402ad0003581405008020e0d6
  | 6, 0, 11 => 0x3600c0a00021c58140302920022060501c30010011d81405009a0000d60057406010002d4140500810400d60500c0a01102dd814034481470006d380dba05008018068902804009a60500f4c050080181453018005c0b6b41bc0a6e008818f40302804002e60500dca010002d81403028e0000d6
  | 6, 0, 12 => 0x31c0605008014000a0181470205018140272001c581405000b81aac6052581201000358000302804409a5360140200238358d86f079b8022060500c0a01578358140381014022060500d7c0500801814033c0005c0b6050940a00020358d803d40140200637814dc12002418f42502804000d6
  | 6, 0, 13 => 0x639e80a01000358060602804000d600028a6d21c00141496028005c0d6360140200440358640300800400b61b94c0605008018140302a5000b16050175401000358140702804000d60514e04d2008018140702804080d6000dc0605000b94649601814022060500c0ba9000b9800036e804000b5
  | 6, 0, 14 => 0x37814dc00022418000a0c004000d50500c020005b5db58320181402006001b00605200014153601814022060500c0a20468b98060644814020061b9bcdc01442dd814053d838000d6460c8060500881864030280400a760500c3001001818146f37006ceb76051bcdc010eadd8140500803560d6
  | 6, 0, 15 => 0x501402006783586403029000200636014020006aa98153629b48020060514c06380002d8de76370040071637814dc01104498d86f029b8016f6018140200022698140300880160d637814dc01005b98000a01814980050002806780202d4640701804000b6050140200398358d86f370cc00156
  | 6, 1, 0 => 0x9480c0a01000358003701a24028850500f3805000b98d86f2e9b8802060500c0a01103518000a01a2403675056b40605008018006c0381402475461b00605000118140702b48024760500d12011002d8000a5a014028d505014020006d318140302804008460000c0a0100591400030301402205
  | 6, 1, 1 => 0xc0a00021c54d85301814002e6361bcdc0e000558000a01b48700059480d12050080198e03029ec02006056180609008018007a00800160d537a241e6e00801a2c3202804000d600474060900801414037280400b768f0c80605008018658f0181402006361bcdc400002d896960181402006
  | 6, 1, 2 => 0x18180a01005c181405008008e6060023006050900141403029ec000463d00c0a7b008018140500800580d6004a40605008814646f029b9e0206361bcdc01104218158601814002e61900dba05000b98006f079b8022058f1bc0a6e008818de6e00800176460514c0e010002d8de5d3700400716
  | 6, 1, 3 => 0xc2a300605008019246c018141c006056c00a01000358003201824020050501c0605238b98140500ab4004763600f5e05008019e26f729b802e460500d12051f8018140300810400b60500f388900a218de6e00010167160500f5c050080181403009a4000b60500c0a3f0003581403000b9a80b6
  | 6, 1, 4 => 0x501c0605440b98000a01a181c005001b00685008014008202804000d5052580a7b000358000a018147e2053600c1e01001c58140701860022063600c02002382d814530381403356949bcdc011002d8006f370cc00155192240a01000358149602a5000b1605017620100035814534b34802006
  | 6, 1, 5 => 0x51bcdce81002d8006c01814660050523c0a001703581403d9814020060525806001702d8003202804400d53614c06051c0018148f0280400aa60500c0a01006698640500848000d63600c020005a858008c01814000453600c0a01100358140701804080b600028a6010022d4640302ec802006
  | 6, 1, 6 => 0x3d015a401000359246c019d802006002780605008014140312a241c0061900d8805008018158f01814020060000e9605008014006f37038001555700c0a01000358140312838000d600480060500c294646f3700510b764600c0a01004298de6e00801521560500c0200d582d8d8034481402206
  | 6, 1, 7 => 0x28de6e150014000a018941c2050500c0a18008818140701814033563d00c0b310080181405008801ac661ba580605008018d85303814020063783cdc0100241814536900401356018180a01000d1814030280594206050155a0017035800030299002005001b00a000203541405000b81ab16
  | 6, 1, 8 => 0x283c010002d62c3201804000b6050140220170358150c0182402006000280a0167035464031281402206379b80200100558640302804011f6051bc0a6e78081814034781402ce6000c8068900a214157201804000b6190140200020358f403028040047637814dc00175e5864030280400b76
  | 6, 1, 9 => 0xc1e01001c5414030280401b660501c0601001f1806050080135b560514d880500801800320181470005bd1b00605008018f4030280400886050940a00170359246c0197402006192d0060500801815b401814020060501c060500b29af46f029b8031f61900e0405008018fa6c0181400046
  | 6, 1, 10 => 0x3d00c0a0017035814030293000d86000292c940002d4f4030280400aa60500da401004d5865360181402006001b00676008014d89601824020061900c0a01004258000a01b9402e45003c40605008814140300800580b6050140200c70358000a01824020050501402004f835896030280400b16
  | 6, 1, 11 => 0x500f62010002d806dd0280400206191bdc26e008018140372b4802206018140200059c58000a038600247537814dc0017241814960180400d761900c0200058358140302944020060500f6e09008018de0f029b8000460514e0405008018140347814022060500c0a0110181800910181402005
  | 6, 1, 12 => 0x461b00605000b9864030280400d460523c020044035814030280401b960500c0a01568819e26f37004400b60500c0a01102c5815b80181402206001b00618008016ba070181402006051bcdc01442dd8640344804000b60181402001726995c05008001aac68ea580605008018146f370cc413a6
  | 6, 1, 13 => 0x514c0200058359192001814020060561806051f801814030280400b760500c60010002d8000a000b8160d505014020006ef19198f01814020060380dba05008018000a03814029f5000c806011002d4140302804007c6ddca40605008018140362014020060500f7405008018008201804000b5
  | 6, 1, 14 => 0x54d988050080186403028008e2e60514c07b000801814038101402006001b03c05008014149601954020061900c0a01002b181403029ec00c66002540605008015b46c01814020062980c0a01001c58005601814020050523c020006aa98140302920020060501c060500ab5924030301402006
  | 6, 1, 15 => 0x501c06053c01181403ce0941c0060500c0a00171098143300800160d601814f001001c5814030280440f760500c0a7b000b980003028005cc950500c0a01de8018147800800160d60501402007683581403028040180637814dc01103258140701814a2006361bc1e6e008018006c01800080b5
  | 6, 2, 0 => 0x500c0a00468b980032018159a00500028060500abd4017b01814020050500c02201702d9246f079b8020063600c0200058558140300d9c400b60501c06051f91d8003702804000d53d0140200100358a65a01814020060500c0ab6173518150c03814020060500c6c0100181814053d804400d6
  | 6, 2, 1 => 0x4614c0605008018000a028048e6050500d12010002d8008c01814002e53d01402006f03581403008013e0b6050041c00058358f40702804000d63601402000583581405008811a0d60500c020050a4d81407018147e88637814dc011060980032018147e0051901c061800801815360181402006
  | 6, 2, 2 => 0x362580c050080191803029e002006056700a01000359246c0181402a961900c0ad20088181403028077c0060034c0605008014000a01804d20b5050780605000b98d86f2e9b880006361bcdc0110055814056900400d861900c0a01004d581403008801693600028060500109415a10181402006
  | 6, 2, 3 => 0x525806094a001814014a000160d63614c0a01000358fe32018140200619014020006b198140380814022060500c12010011d864032f01402006003680605008014a80569004000d6001b00a001703541405690005c0d61900dca05008818000a0280400cf505259880500801814530386002006
  | 6, 2, 4 => 0x3e9b00605000b9814050091c400d64600c0a010047d86407028040047636014f00100035814031d004000b62a00c0a010011d81403df814022060500d120500cd58d8030280440fa61901402001703581403029ec02af6056180a0100035864dd02804000d6001bc1e6e0080140032018941c005
  | 6, 2, 5 => 0x50140288100358152f0180400a160500c0a011070581403cf814002e605078068900a218145302b48022060000c0200058554de5d37000087160500c0a0017285950036e814020060500f8005008818000a0181481075491b006050088181403a51e0020064600c4a0500881814030c00400206
  | 6, 2, 6 => 0x501c0a01440358146f371020e0b6054bc06011002d8140744814024761900d1e050080186403028040060605004000b06ab18640302804412360500c0a201702da2c036e814020060501c0618008118140302881c82e637a24dc010005581403028005cd860501c0a01238358d8032e80400476
  | 6, 2, 7 => 0x1900c0a01002c580605008008e9a66f9e8060500801aba0302804000d64b00c0a01001c5800a80181402005002580c0500801400920181402a95052580200058358000a01bac0200505014022006aa9814032a80400b16001bcdc0110055414055300400876000dc06010002d4140302801a8736
  | 6, 2, 8 => 0x514c0a01001818640302802142e60514c0605100b99dc5301814700064600c0a01001c5806dd02804000d60500c0a01004ddaba0344814020063783cdc0e001c581405b9804000d60501c3c050080181403008811a0b60500c0bc2008018149601804013d61900c0a0156801806050080134dc6
  | 6, 2, 9 => 0x500f38010002d81403028e000d8637894dc0e0024186e0500801100d6053480200440358140500802ce0d61900c0a011041d9246f37005520b601b751205008018015d01814022051900c0a78000118000a0f06002005002b80605008014006c29b48020050500c0b15008818d80344814d0006
  | 6, 2, 10 => 0x36604060500801814070280400a160500c0a7802035864053d804000d63614c06010002d8140300801433a6018180a010011d8d805008001a716001b006001702d400036e8140220537814dc78022698149603815280060514c0a01568018d89b01814020060500c0a006a0b18000a0183800f75
  | 6, 2, 11 => 0x500d12053c0118f40302804000b60500c0200442858140302f10022060561806010002daba6f37004400b605348020006aa981407cf81402006462580605008018140500803860d60500f4c05000b9800fb02804000d5050059400058358640302e60020061900c0a01102698150c02804000d6
  | 6, 2, 12 => 0x500c022005ce981405e4004000d60501c0a0100361865c701814020063e9b00c05008019040701814020060500c02471002d8140500801260d6002940605008814d803e3014020063600cf0010002d800f10181402005050140020170358d86fc69b802006018180a0100221815c501bac02006
  | 6, 2, 13 => 0x362580a0100035806dd02804000461969c0605008018140372b48020060500c02881002d8145301814702060500c022005a85806052e804007160500c0af000881864070181402206052d00a010018181403009a416a160500d1e05008018140302804006060500c0a01021818d805008001aac6
  | 6, 2, 14 => 0x3600c0a01102358de0f37004008860501402380003581403028055a0060500c0a01002c58640300800169363600c0a0100241815b8018140200605258074a0080181407018048e0b6055f80605008018a85301b48020063d2240a010003581405008019e8860514c06d2000b981407028005c0d6
  | 6, 2, 15 => 0xe0605008014140500ab41aac60523c02000583581405000b8e60d6000280701070014140701805100b6001e80a0110035464030280401ca63d14c0605008019186c02804000d60500f4605008818d80701814000460501402004583594a6f37004400b6001e80605000b941405e4804000d6
  | 6, 3, 0 => 0x2300625070014d803ce014020063600c0a01000d180005008001a715001b0065d00011518032f014020063600c0c05000118140504804000d60000c0a0100415414030280401cb60500c0a00172118000302804017953d00c0a78008018145301814980060514c0e050088181405008025a0d6
  | 6, 3, 1 => 0x514c06d21c0018000a86348020053d0140200020358de05371a00071637814dc0017649815c502804000d60501c060500c1d8de053701040716054bc0a0100035814053d804000d6900c80605000b9815860381402476191bc0aa6008818140156800160d61901402002383581403028805cd46
  | 6, 3, 2 => 0x500c3001000359186f029b8242060514da401000818149601824022060500c0a015b0018f403028041c006e65740605008018d86f079b8000460514d1e01000358f40500c3c000d60500c4a05020818fa030280400716366180605008018007d0301402005000291e01002a94640500801100d6
  | 6, 3, 3 => 0x501c0625028118d80302804007560000c0a01002414149601814402e60543006010002d8062502804007160500d1218008018140701814022063783cdc01390018142500800160d6050140200468358000a01814008453600c0200059c58d8052e804000d605014002e160358140300ce0000b6
  | 6, 3, 4 => 0x50780a0100035800034e81402005000280618008814d86f3700400156000c80e050091d414030080017cd6460c80605000118145303b4802006002300a01000354148902805100d60501402ad002b18d80701814024760500c00201702d814b401814028d603ac806050080186405008001aaa6
  | 6, 3, 5 => 0x379b8020005a418d88f02804000d61914c0605000b981407018005c0b60000c0c05000114141e44814020063625806010002d814070181403ab61900dca05008019186f029b808206361bc0a6e450018f40300800160d63601c060500a218140302804407360500f38053c0118f4030280528006
  | 6, 3, 6 => 0x500f7e05008018000a0f014022058b0c806050088186403029e0002e63600c0a01003e98158601814f00460500f92010002d8140520004400d605014023f00035814030280401ce60563c0609008018148f00838000d6491bcdc01000558d86f029b8662063ea30060500801800030280400345
  | 6, 3, 7 => 0x3f80d1e05008018d86f029b940006052580a94000358140500802740d6002780605000b94de053719002206363d0065d008018d80500ab4000d60563c0605000b981405008008e0d64f1bc0a6e008818de9c37004009a605014020006f3d814030280441326461b006010002d8de053700132716
  | 6, 3, 8 => 0x7880c0a01103918060602d08020060500e800500801814030280510b760501c0636008018149644815280061b81c0605008018140500801420d601814020038ccd8006f079b8000450500c0a01007058007f02804000d50002806050229d4fa6c02804000d60500e04050091d8006a0181402005
  | 6, 3, 9 => 0x3d2580605008018de6e008002a93605014020006b618146f029b8021d6360940a01000358000a4b015282054100c0a01000358000302804007551900c02002382d8140312814002c6521bc0a6e008818d853018141c006051bd4c01442dd8000300800167150567c0a01000358f4030280400ac6
  | 6, 3, 10 => 0x1914c06051c0018146f370114e0b61900c020005a859040344814020065f80c0c05008018640302804400d60571406010002d8003201814f0045051bd126e009718140500880160d60500cf6010002d8de0f37004001560514c06010022d81403e80140200636014020006c198140500881c80d6
  | 6, 3, 11 => 0x20806050088158e6c02804000d6052240a00170358153601814028860500c002e1602d8d8030781402006000280609000b94065e128140200601b740a01000b98640344814022063783cdc01101c59246f3b1b802a960500f600500881800536e814020050501c0a3f000358000a01804007c5
  | 6, 3, 12 => 0x500c0a01007458d80701814002e6001500605000b963a9601824020069000c0a0100269800370f014020051900c0a0109081814031b014020063600c0a00020358158f0181470006000283cd2008014d86f3b1b8022060500c02004682d8145301816ea0060514c06090080181403cc81402006
  | 6, 3, 13 => 0x507806010002d904030280401056379b802440005581403028059c0d6051bcdc88172dd8de6e0080016b56190140200850358145302804400d6491bcba6e00aa58645303814020060023006010002d5186f029b8002c6000280a20170354a85301814020060500c1278008018d8034481400046
  | 6, 3, 14 => 0x3f9e80605008018f405008001ac663600c0a01004e58d853019740200637814dcbb001c5af43201814020060500d8805000b98006c01974002e505014f001100358148f028055a0061900c0a00173518d80303014002e6001b00605020817a65401814020060501403d2000358a803029e002006
  | 6, 3, 15 => 0x514c068900a218000a01814a2005000280689440b94000a0f01632005001b00e03028114f405008005c0d63600cba780080181403028005cb760500c80011002d8060569004007161900c0a0017325864030280408206050140200ea0358006c00800160d505348020005835815860186002006
  | 6, 4, 0 => 0x2980c0a0100269864070181402046052f80a01000358fa6c01804000b60500c0a01002f180003028005c9a53600c0a7b008018de05370805cc9600029a401003614a80381014020060525806940002d8140381014002e6361bcdc041002d814030280400d76192580609008018140312814402e6
  | 6, 4, 1 => 0x3600c0a010020d8140344b1002886054d80605ba8018006c0181400735050940a0e00035864030280401ab60500d1205008818d80302838007160500f3e010002d800c702804000d50000c1e05008014140500838400d60501c06180091d8649601814002e6018180a010002d814b402804400d6
  | 6, 4, 2 => 0x501c060500a7d8140302bc0002060500c0a011075d8153601814002e60514d12d200801814030280401d663d00d1e05008019183201814002e60500c0a01007558140300881c80b60500c020005b618d80302804008d60501c061800a2180032018600200501814f001002698145369004000d6
  | 6, 4, 3 => 0x28a6d2008814000303014002e5056192c054a0018000a0181402b65461bc0a6e100b98140500a50400d60514c0e05008118de0f37004000b60500caa050080181403000b8160d637814dc0100345800b301814020050522402004403581407018fc000b60500c02002502d814034480510b76
  | 6, 4, 4 => 0x1b00605000b14d80703014020063500c0a01003618000a2986002005191bc1e6e00801814070f01402886000c83c05008014de053703800906ec2080605008018d81e0181402006051bd126e0087580ef301814020062980c0c050080181403448005c0b60514c0601002858f403028055a006
  | 6, 4, 5 => 0x63814f60100035814c501804000b605348020e0003586e0302804000d6900c80a01000358140362004008860501c0605004d181405008015e0d60514c06011002d9186c018141c006000280a0156ab14d80569004000d60002806201702d4140302804d20060501d88050080180606029e002006
  | 6, 4, 6 => 0x500c02ca0024d814030080110b76379b86600059c581407cf814024769494c060500801815360181470006000c92c054a0014d8032e804007160500cf0011002d8060500801527161b80d1205008018640302804002c68580d1205008018f4031281402006054d8068900a218646f129b81c206
  | 6, 4, 7 => 0x3600f3e05008018140381004008862a2580605008018003701814022053783cdc78008018de6e00880161563600c0a01002858d86f37000580b601814029400269814053d800080d60500c0baa008018f4053d804000d61901402000583580003028380071505014022006ab18140319804400b6
  | 6, 4, 8 => 0x3600c0a01103918d8030280400d86050040020058358000a01860020050000c0a0100341414030088016b760500c0a7b070018146f37004001d60500c0a01239818dee137004009a6052580a01100358640302ec402006003300605008014158f018941c0060500c020e0028598e7a0181402006
  | 6, 4, 9 => 0x500c0a010033d8de5d37004009060514c06051f8018d807018147e0060500c020e1002d864a8018140200636258065d00801814b401804400b6379b81c00059c581405008014e0d60500c0a01441818140701860002e6018140200101c58d80302804400b601b740a010011d8646f729b802e46
  | 6, 4, 10 => 0x461b0065d0080180e0302804007160001c0c05008014140520004000d64600c0a01002a58d86f37000081560501403d9000358d80344814002e69e01c0605008018157201814020061914c0a01000358140700800160d6000c80a001703546e6f37004400b63600c0a00170358140302804014c6
  | 6, 4, 11 => 0x2a00c0ad2008818d803ed01402006001b00605100b94148f02b48020063e9b00685008018140302b48402e601814020038d5d8d86f370c0000b619014f0010003592c950181402006002300605070014007a01804000b5190140200069f981403ce0140220605258068900a218000a0f01402005
  | 6, 4, 12 => 0x3600c0a01390018000a0280400875051bc0a6e103c98d80500801520d6051bdca6e78391af48c01814020060000cba01001c55e26f029b9e0206920c8060500881814033a014020060000c0a01003714060602804007160500c02941002d8d85301814022060563c0a010003592c0302804009a6
  | 6, 4, 13 => 0x361bcdc201702d9246c0181400046050140200720358146f3703840f760523c0a01670358f405008008e0d6001b00a0e000355180302804009a64600c0a01000818f40598804000d60514c0625070018140701804014460500f4689008018640302804402e605618060500881864036e81402206
  | 6, 4, 14 => 0x3601402001003592c030301402006378154c01001c58fa6c018141c0064601c0605008018140300803ba0b63783cdc01001c58000a37814dc315052d0060500b9181403ee014020061900c0a010027d8f40500801100d6361bc0a6e203e98640500838000d60500fb60500881a403201804000b6
  | 6, 4, 15 => 0x50140220069818009102804000d50525806011002d8008c0197402005c29b00605008018f405008001aaa64600c0c050080181405008001bde6001bcdc00020554140347814002e60500c0a00171818000a04804000d5054d806051f8018149601814f600605618060500ead8000a379b8025c5
  | 6, 5, 0 => 0x3d00c0ad2008018157e01814002e6362c80605008018140701d2802006052180a01000358003229b480200559a080605008018141e01860020060514c0a01000358640500a50000d63614c06d200801814030480400b163601c0a010003581405d9004000d6001500a01000354148f02804400d6
  | 6, 5, 1 => 0x1914c06010002d9186f079b8020060500c020005f7d80032018005c0b5053100a01000358006c2e804000d5050146601000358d80602804000d60501402ad100358145301814018860500c02005382d9a60701860020063783c0a6e070018140302804016f60500c0aad000b981403028005cb16
  | 6, 5, 2 => 0x2b00c0a010018181407028055a0d61900cf0010002d81405008016e0d6361bcba6e020818004b0181402005000280605780814140302804017163600c0a01000558000a0181402ce5001b006330002d414030c0040047637814dd04001c58140369005102060500c80010002d9f60302804000d6
  | 6, 5, 3 => 0x5430060500881814070181403676379b80200841c58646f029b881076018180a5d008018150202804000d6003e406010002d46405008001aac60563c06010002d814053d8001ac66050940a01100358d80302804407163e9b0065d008019186f129b81c206054bc0a01003618000a44805100d5
  | 6, 5, 4 => 0x51bcdcf01002d864030280400906001b0060e0002d4649602804000d60500c0a0100639814053d8005c0d63600c02005482d86e0701814028860501403bd000358000a028e0000d5050780a010021d8140300b28400b600014020006a694de0537006150960501c06d200a21814b402804000d6
  | 6, 5, 5 => 0x362580605008818153602804000d6f00dc0605008018de8937005107160501c060500f0d9183202804000d63d00c0a01100358140701805940b6000280a01578354140302ad8002e61900c0a011023581407018607e006361bcdc01004398000a0181402695362fc0605008018df0d3700400716
  | 6, 5, 6 => 0x18140200069c58140302804408b6000180a01000354000a0180594935000280601442dd414d501814020060500d1e01002218000a02a5000b153600c02001002d864030280401e1637814dc0110241814074781402006002c80605008014140701814402e60514c0605002118de0f2e9b802006
  | 6, 5, 7 => 0x514c0a0110235a2c8c01814020060500c0a20171cd814034780400d860501402006a03580689028040071600028070200a214d86f029ba2a2060500c0a3a0080186403ce01402006361bcdc00170559186c01814022060501402004421d8148900800160d60500c002e05a4d8062502804009a6
  | 6, 5, 8 => 0xc0a01101c54fa0303014020060500d1e01002a98140302824022060543006d2008018000a00880160d50500c0a7b002c58145301804000b6057880a01000358140500ef8000d63601c06010002d81403d9004000b600028de6e008754005401804000b50000c0a01000554d8f40181402006
  | 6, 5, 9 => 0x500d88010002d8012902804000d5001b0060f008014d86f2e9b8002c60579406050080181405008101aac63663c0605008018d80303004000b61900c0a01238818140369004009363180c0c05008018140302930020063f8c80a01000358140302f90022060578c060500801865860181402006
  | 6, 5, 10 => 0x500c4b9f00801a426c0181402006000280636008014140300800167c63d00c0a01000819246c01814002e605714060500881806061281402006f30c80605008018140302807520060501400471703593c6f029b8402e6054bc06050088181403029ec0220605014f60157835a406f029b8031f6
  | 6, 5, 11 => 0x3600c0a5d008818d86f029b9e020605004000405835814030080016b76379b80220059c586407018140247605014008817035a4a6f029b8022064600c0a0100035a486f029b8032368f5740605008019360302804007163514c06050080181407028048e0b6052580a0100035864030280510206
  | 6, 5, 12 => 0x9000dba05008018000a028fc000d50002806380002d4f4030280400de60501c300100035806050080135ca61901c060500a21814b401804000b60500c0a3f001818640302f9c020063d01c0605008018140381004000b6191bc0a6e940819180344814020060500c4a011002d8646f3700400156
  | 6, 5, 13 => 0x460c806010002d8145303814024760500f3805008018141e0181402206362240a01000358000a038148e2e5001b00609008014140701814028d648814020006aa981405000b81aaa6001bcdc00170554008c01814022051923c0a01000358000302804011251925806010002d8de25079b802006
  | 6, 5, 14 => 0x501402ca0003581403f401402006920c80605008018011d01814020050500c0a01652dd814530381402886001b00a01100354140569004400d63f80c0a01000358011c01814020050002806010035d4640500ab4000d6379b8f001000559be7a02804000d60501402009a8358153601804000b6
  | 6, 5, 15 => 0x5017d20100035800ae02804000d5ae94c0605008018000a12838000d50501430010003581403ce014d00060500c4a05200818006c0180401085361bcdc01442dd800000183c02004004780605008014158601814020060000c0c010002d414e502804400d637814dc40101c59186f37004400b6
  | 6, 6, 0 => 0x54d8060500cd58145369004004760500fb605008018650c01814020060500c0a01102858146f729b802ca60000dba05000b94640302fa8020063e9b00605008818140302804d2a16190940a01000358d86f2e9b8402e63600d8805008018149601815282060500c02006a02d801210181402005
  | 6, 6, 1 => 0x4a406010002d406dd029e0020060500c0a01103618d8031281402206379b802000a90d864030280400936001b0068900a214000a0195402005000280e0500cd54d8030280400b761900c0a00172698640302800402e63783cdc01004cd81403cf81402206051bc0a6e204c98a6036e81402006
  | 6, 6, 2 => 0x461bc0a6e2008181403028805c0d61901c0605000b9814536900400d860500c0a01102a981407018147e2064600c0a01002418de05370805c9a60501c060500a2186e1e01814020060500c00471702d8f40500800160d60507806d2008018d8038101402006f5ca4060500801814030080016ac6
  | 6, 6, 3 => 0x37814dc0154ce58640302f240200605017d801000358140344814402e6054d80e050091d8000a01801d00b5361bc0a6e101cd8146f370043a8863600f5e5d008018145301814f00463783c0a6e0088181403000b816a163783cdc00021c58148f02804000d6050140200069818de053719000906
  | 6, 6, 4 => 0x3cc0605008014060602b4802006378f81e6e008018003200800160d53d14c0a0100035864030280614206379b802000a9c58d80300800160d64600f3805008018007a028005c0d500028063f0002d4140500ab4000d605014020006ac58d9360181402006018140200389d5966320181402006
  | 6, 6, 5 => 0x1901c060500c298140304804002060500f84010002d814036900400d86050140220838358140302806700060500c02009a82d814053c000080d63d014f001000358d807018141c006000280605780014000a018156c2e50507806058c8018d80344804000b60500f3ed2008018145303814002e6
  | 6, 6, 6 => 0x361680605008018a803028040020605004000b06b198140500801ee0d63600c0c050700198e0302804000d60500dca011002d8000a018252800501b740a014a0018646f029b808a76931b00605008018d8032e80400a96197140605008018006c01804400b50500da4011002d86403029ec02006
  | 6, 6, 7 => 0x501c02002382d8de0537038407160500c0a01f68018158601d2802006052580609000b9814070181403d4605004002e058358000a029ec00c65052580e050091d8640302804008d60501c0605ba8018140701824020061900c0a00170b181405cc004000d637814dca0001c5924030280400716
  | 6, 6, 8 => 0x197bc060500801814530381470006361bc1e6e07001814070080016a160514c06d20088181453e2814020060501c0a011003581403f7014020063600cba010008181403128141c2063d00d1205008018a807018140200637814dc0100241814030480401ab6461bcdc01000558f40500838000d6
  | 6, 6, 9 => 0x1b0060520081414010002d260d60514c0618008018158f4b015280063601c06180080181403f901402006051bc4a6e8a8818007a018140220537814dc01105158000a01860002e505014020006fc58641e0181402006f81b00605008018000a038147e4750500f6e05008018000a018cc013a5
  | 6, 6, 10 => 0x54040a0100035814037281402e46462480605008018640302900022060500c3078008018060500800409a60183c0a01001c592c036e8140200619015a401000358f40500a50000d60500c0a0156ab18140347804000b60500c0200059818de0537004014860514c0a01002358d8070197402006
  | 6, 6, 11 => 0x2b01c0605008018649601815280066d150060500801918036e81402006000283c05000b94140300ab4000b68b0c80605000b9814030080016b161900c0a0100371815f301814022060501c068900a218d8030317402006000280601004f5406060280400a96901bc0a6e850b98140302f9002006
  | 6, 6, 12 => 0x501c06051c001864030280400a16a69bc0a6e7808180e0302804009a63d00c0a010001181407028600247637814dc64000b98062502804009060500c0a7b00801814530f01402006361bcdc401002d8d80302b480220605004008b0583580003030141c0050000c0a01003255186f029b81c206
  | 6, 6, 13 => 0x292c094a0014000a01804014450514c068f00801814033a014002e637974dc01101c58f403028061e0063fa3c0a010003586403cf81402006491b00a01000359182502804000d63600cbc050080181403028056cd460500da40107081814030280400426900c80605008818005a0181402005
  | 6, 6, 14 => 0x140500e30000d61900c0a011002d8f405008001aac6018180a01000818de0f3700400a961900c0a0110391864030280400d860500c02208382d8154002804000d60500cf0000202d814038106002006
  | 7, 0, 0 => 0x230de6e0080016c6c37a240a6e00011c000036014020006a800140569004000d6901bc0a6e0080134e3237814dc0109081c000a0f00c0a01003028de6e000b8580b7361bc1e053700400e00051bd12a600a218646f44814dc01103828dfb0029b8022070000118030280400a000500d120500a2181407018140294003800646f029b8f0046
  | 7, 0, 1 => 0x51bcdc400088016e3237814dc0017325c000a01e7c0a010030c8de053700408207052580e030280400e0a01a240a010002dcd86f029b802009cb80014030280400a16bd0c8de053700400e003e9b00605008018140302804000b06b800d86f2e9b8002e6000292c0302a5000c00361bc0a6e020818149601814020010380014030290002206
  | 7, 0, 2 => 0x361bc0a6e07000e2e0a2980c0a0100035c006f07814dc010030001403028005c0d60002806050080154c000501c06051f8018006f029b8002e4d3000140302804400b6051bc4a05370805ce000500c0a01103918000a0181402006c3000d80312814020060525806050080356e00051bd126e440b98d86f2e9b8f001003828de05370005cb77
  | 7, 0, 3 => 0x500d12c40280400e001900c0a01004298000a2980c0a011030280689029e002007051bcdc010012816e00000280605100b94146f449b802885bb828de05373c0002070500c0a78008001ae8c191bc0a6e000b9c146f3700440e405b828a603448140200737814dc780080134e000500d1205000b98006c37814dc0039b028de89029b802207
  | 7, 0, 4 => 0x191bc0a6e0080058e0a2980c0a0100011e166f44814dc010038280689028041c007461b0de053703800e0a01814020e00035c000a379b8402e05b00014030280401d4600000d8030080016a00361bc0a6e000b18000a01b48020005b02806890280400b770002806053c00440c00057d00aa60080181407018143001003828de89370005c0b7
  | 7, 0, 5 => 0x500c0a014a0001ae000500c4a05070018003737814dc011030280e0302804006070002806050083840c00052d00605008818006f029b81c0038b0283c030280400887051bcdc330088016e0a379b802ca0024dc146f3700400885bb9b0de5d3700400717051bcdc780088016e6f029b80200549c5c6e6f44814dc01003800140500800400d6
  | 7, 0, 6 => 0x28060500a5040c0a01e7c0a010011dc1403128140200103828de6e00838400b70002806890080110c6f029b80200101c5cd86f029b8022005b800007a0181402005361bc0a6e00881c8e0a01a240a014a001c000afa014dc00173028de6e0088016b7700028a6036900400c3237814ddb100801c000a03814020006b02a6c034481402007
  | 7, 0, 7 => 0x1bcba6e00800e2d24191bc0a6e00881c149601814020006b8001403690041c0060048064030280400c6c37f680a6e00801c006c37814dc20173000d80302b480200637814dc01001c6aee0a01814020006ab1c008c37814dc0e0030280e031281402007051bf38053700440e8c361bcba6e00801d186f029b8020054b9b0de89029b8002e7
  | 7, 0, 8 => 0x280e030080016c00000c80605000b94000a01814020053b000140300800400b60561806053c00400f20191bcdc010002dc000a4b00c0a01103248d86f029b800047000c806050080016c8c37814dc0100269d186f029b802001038292c034481402007191bc0a6e008805ce0a01e700a7800801cd86f029b80272003de9186f029b802007
  | 7, 0, 9 => 0x28060500801c8c00051bc0a6e78081800003600c0a0e0029b0de0537004001570500c0a010002d26e00361bcdc330002d8146f37100020005b800d8030280400a96000c8de6e000b816c000563c0605008018146f3700400a705b828de0537004016f7000c806053c00400c000500c0a40008018008c37974dc0100300064530181402006
  | 7, 0, 10 => 0x500c0a01568001ae00052240a01000358646f029b80200483800000a0182402005001b0de6e0700016c003600c0a01000818140302b4802001039b0de6e00801520b70500d1e05008001ae0a379b802ca1002dc000a37a98020005b0006403028041c006003e4de6e0080016c6c37814dc01101c5c14530181402001738c8de6e3c004000b7
  | 7, 0, 11 => 0x191bf38053700400e0a2980c0a011c001d186c37814dc01103828de6e000b816937056192c030280400e6f12814dc0100269c000a379b802ca49b000146f3700510b76361bcdc010008016e000500d0c05008018000005014022006a80064030280528006001b00e030280400c000500c0bb200801800002a00c0a010028280e0302b4802007
  | 7, 0, 12 => 0x1b0de0f3700400c000500e0405008018000a018940a01103000000a01a2402885000280a01000101ac000500c0a01002dd8006f029b8022038b02806254481402007001bc0a6e008002ac0a37814dc20171cdcde89029b8020038b8001403620140200600000d8032e80400a000500c0a33008018140312814020006b800d8030301402006
  | 7, 0, 13 => 0x461bd12053700400e00460c80605008018146f129b8022005b9b0de052e9b802207051bcdc010002d6ee00051bc0a01007d5a3d5d37814dc010038c8de053700510207909b0de053700400e00192580605008019246c37814dc00173828de053700752007001b0de055300400c000002806051c001400000181402004d280014b40181402006
  | 7, 0, 14 => 0x51bc0a6e00b296ee000002806011002d4011c37814dc0100302806050080016a17460c8de6e0080016e000500c0a01003518146fce014dc010038280605008008e0b70002806890080016c000000c0c05008014008c37814dc01103000de0537004011260002806010002c1ac6f029b802004d729c646f029bbce0100380015360181402006
  | 7, 0, 15 => 0x191bc0a6e000805ce000500c02000202d8000a0181400881730c8de05377a8020070514c0605008008ee000500c0a00238b98012137814dc0100300014030280400ac60000252030280400a0a37e700a6e34001c146f12814dc40103800d86f370040108600000de0f3700400a0a0380c0a0100081c011e37814dc01003490646f029b802007
  | 7, 1, 0 => 0x1b00605008001ac0a01815a40100035d186f029b80200483828a6030280400d87000001403028fc00a000501c061800801bd72937814dc01003802526f37004000b6361bc4a053700440e00050780aa6008018646f029b8020049b800d86f449b8028860500f38250280400e6c37814dc01002ddc14530181402004438c8de05370005c9a7
  | 7, 1, 1 => 0x2806050c00400c0005014020006b198000a01b940a011030c8de053700614207461bf38053700400e000500c0a0165001800003600c0a01102800140302b4802206000280605008026ac0a4b00c0a0900801c146f44814dc20173800d803448140200600028de6e003a016c0a01a240ad200801cd86fd7974dc01003800003202804000d5
  | 7, 1, 2 => 0x361bcba6e0080040e0a378940a6e07081c000a01a3c0a0100300014030280400606191bc0a6e000b858e9237814dc01001c5c146f729b8022005b9b0de5d3700400a97001b0de6e0088016c000501c0a010011d8000a02804002e06b0006403128140200600028de05373c000c000500c0be9008018d86f449b8020005b800000a018941c005
  | 7, 1, 3 => 0x500d12050080040e000500c0a011041d8140302804002006b8001403029e000046051bdca0537005c8e8c491bc0a6e00801c14960181402004438c8de05371000220737814dc010008134e6f07814dc01001c5c00001900c020005a8292c030280400477001b0de053710040c000500c0a01568018000a01814020058b000146f370cc013a6
  | 7, 1, 4 => 0x191bd1205370005ce000501c0605008818646f029b8022005b8c8de053700440e47051bcdc011041c16e000500c02001702d8140701a240a01003828de6e3c000080b7000280605cc00400c0a0380c0a0100035c000a029ec020006b480646f029b80220700028060500801eec6f12814dc0100241c006f029b8020064b028068902804d0007
  | 7, 1, 5 => 0x28de055300440c00050140200238358d86f44814dc0e003828de05370005d6f7051bcdc01cf00016e3237814dc7800881c146fce014dc00023828de25029b880007051bd12055300400e0a0380c0a0100011c146f029b9e02072380014038081402006000c8de05370805cc001900c0ad2008018006c379b802000ab00014030080016936
  | 7, 1, 6 => 0x500c0a780080016e0a018940a010011dc000a02804000d553000006f3700400155491b0de6e0080016e00054bc06010002d8145301814020005b8c8de05370041c207901bc0a6e0080214e000500c0a001702d8006c37814dc0e103000140500801100d600028a6056900400c0ac794c060500801c00923600c0a0100300118031281402006
  | 7, 1, 7 => 0x514c06053c00400e00361bcba6e008818146f029b866011038001403029e0002e6056180e030280400e6c379b8020005a4dc146f029b91401003800015d0181402005908dcde053700400e6c37a24ba6e00801c0037378154c01003000145301814002e60002806e50280400c3237a24dc0100221cde0537004008838b800000a0381402475
  | 7, 1, 8 => 0x1bc0a6e0088134c000500c020005ce98000a01804004705b028de6e3c0005c0b7361bf50053700400e6c37814dc00021c5c140344814020006b802ba6f37004000b6051bc0a6e008816ee6f44814dc0100269c00320181402004d300064030280400206051bf4c053700400e0a37b94dc010002dc000001b740a01002bc4de053700400207
  | 7, 1, 9 => 0x2807a30280400c00361bc0a6e200019183237814dc011038c8de053700400a770002806890280440c32379b802001002dc000a01804008805b0006e6f029b8002e600028a603028e000c000500c020005a858145301814020e003800140302804400d6000001403029e008a0a37814dda9000b9c00320380c0a010031bc0a6e009c800717
  | 7, 1, 10 => 0x51bf3805370005ce0a01a240a0100011c000a37a24dc01b3b0280e0302804002e7461b0de053700008e0a37a24dc011002dc140302804000406b800de05370040164600028a6070280400c3237814dc4000801c14530181402940039bc0a6e00800089a700028de6e3c01016c0ac7a58060500801c15362980c0a01003800007a02804000d5
  | 7, 1, 11 => 0x280e030280408c00461bc0a6e090018000a4b00c1201003000d8030280400476004a4de053700440c0a01815a4010011dc000a018940a0002300014030280408206001bc0a6e00010e2d2937a240a6e00801c0032378154c010030292c0302804000b7051bdca6e008016ef1e191bc0a6e00801c000a01814002e6a30006e6f449b802886
  | 7, 1, 12 => 0x361bd12053700440e00361bc0a6e1980181403ce2240a01003801186f029b80004600028060500800e6c0a4b00c0a7800801cd86f079b8020038b800000a0186002005491b0de053703800e6c37ebc0a6e00801c000a018140200d5b028a6960181402007051bcdc010208016e0a37e71126e00a21c000a4b00c0a00173000d8030280400886
  | 7, 1, 13 => 0x191bc0a6e008023ee000500c0a01000b18003237a24dc014430c8de053700400b7700028de253703840c0a01814020010235c146f029b802ca103800de053719002006491b0de763700400e004f1bc0a6e00801814530181402009ab828de25449b81c00700000141e0280400a008b0c80605008018012037814dc01853230de0537004010a7
  | 7, 1, 14 => 0x191bc0a6e0080212e00051bdca6e00b91800f137814dc0110302b1e031281402007051bcdc01000b016e001900d1205008018006f079b8020038b000140302ec4020060002807b00280400c6f029b802004d6d5c003201814020006b000140500800160d6bd1b0de053700400e92361bcba6e00801c0000052580a940028c8de25029b802207
  | 7, 1, 15 => 0x501c0605008008ee00001b00605000115186c37814dc001738280605008005c0d70501c0605008fc00e3237a24dc010002dcde0537004002e4d3828de6ed8804000b700028a605008001ac0a01814020006b19cde0537004000b38b800000a028005c0d50000064030280440a001900c0a01090018006c379d8dc0100300000820181402005
  | 7, 2, 0 => 0x280a01070001ac6f029b8f001001c5c146f029b802207bb800de05370005cc960514c06250280400e00361bcdc000202d8000a018940a00173000140302804402e646480de053700400e0a37814dc01002ddc146f370c0020005b8280e030280400887000c806050080008c00191bcdc011002d8140344814020017380014053c004000d6
  | 7, 2, 1 => 0x1403000b816a8c37814dc7800801d246c37814dc0154b828de6e0088016937051bd126e0080016e0000028a6d2008014008c37814dc00173000140500a50000d6000283c050080110c00bd9bc0a6e008018146f37004402e05b9b0de6e0080016157051bcdc01b388016e0a018940a7800801c000a0181402004fb028df9c129b81c007
  | 7, 2, 2 => 0x292c05008001ac00000dc0605008014006f37004000b0ab028dfc0029b80220700028de05371020ec92361bc0a6e00881d186f12814dc011038001405008001aac60002806330080016c8c37814dc010047dcd86f029b802207d380014033c004000b6000c8de253703800c000514c06010002d8646f72814dc0110382806053d804000d7
  | 7, 2, 3 => 0x15006056900400c00001b00605000b94000a01815a400173574de89029b8020070500c0a010011c1ae0a4b00c4a0500801c000a01e700a01003001246f029b802a96000dcde6e0080016c000500c020e0002d8646f029b8022091b8292c030280400b17051bc0a6e100b816e003600c0a010002d8000a01814022046b028de0537081c82e7
  | 7, 2, 4 => 0x500c0ad23c00400e3237814dc011041dc00320181402001730001586018140200600574de053700440c001900dba05008018646f029b8f000023828060500801100d7051bc0a6e8a80440e6c37a240a6e34001c646f029b8010a17382806890280400477461bc0a6e00800e2e000500c02940002d8006c2980c0a01003028a60302b4802007
  | 7, 2, 5 => 0x500e04056900400e00529bc0a6e008818d86f371e0020005b801e26f029b802006051bd1205371e008e000501c06050091d8146fd3014dc001738c8de0537004409a70500c0a010003554e000500c0a01440818006c379b8002e05b000146f3703800f76051bf386e0080016e000500c0a012388181403448140200443800d803029e002006
  | 7, 2, 6 => 0x1bc0a6e00802f2c000500da401002218000a018140200b3b028060500800400b70500c0a0100081c8e3237814dc0100729c000a028055a0006b0c8de6e0080016937361bc0a6e0080120e000523c0a01000358146f37005102005b800149601804000b637814ba6e00800e2e0a37814dcf000881c000a0380c0a01443028de6e00880173a7
  | 7, 2, 7 => 0x280605e400400c000500c0a010024d81453018140200103828de25029b808207000280605000805cc000500c0a010070d8000a01805940005b480646f029b8002e70002a18030280400c0a0380c0a010002dc000a12814020006b000d803028040071600230de253703800c6c37e700a6e00801c006c37974dc000230006e030280400886
  | 7, 2, 8 => 0x51bf3805371e008e0a0380c0a7800801c008c3600c0a01003000140302804008b6000280605e480400c0a379b8020005f35d183237814dc00023828de6e000805c0b70514c0e030280400e0037814dc01002418000a0380c0a001731bc4a053700400717001b12c030280400c0a4b00c0ad200801c007a01814020006b1b0de6e0080016717
  | 7, 2, 9 => 0x2b8a030280400c004f1bc0a6e000b98000a9780c0a010030001403029ec02006051bc0a6e0088264e8c361bcdc010002dc003201814020023b0c8de05371e0002e7361bc0a6e00801f4e0a37814dc0100739c000001814020038a800140302824020060000014010002c1aa3237b940a6e00801c000a01814002e39b028de053700440737
  | 7, 2, 10 => 0x2a6c0701814020070002806250080016c0a378940a6e000b1c000a01814020046b000d8030297402006000280605000b858c00379b80200059c59e26f029b80220723828de053700510b7737814dc01001c666e001900c0a01002218000a37814dc0453b0280e03028041c007
  | 8, 0, 0 => 0x1b0de05370040088700028de25029b80004700028de053700408207051bd1205370040004800028de89029b80220700028de6e00801100b700000146f029b8f004600028de6e00800173a7000c8de0537004009a7000c8de0537004002070000014030280400886000001403028040047600028de05371e0002e700002ba6f029b80200600028dee5029b802007051bc0a6e3c004000b8
  | 8, 0, 1 => 0xa01814002e5051bc4a05371e00200800000140302804000b600028de25029b8002e700028de0537004402e7000c8de053700400047051bd120537004002e800000d86f029b80004600000646f029b802206000c8de053700424007000c8de89029b80200700028de05376c40200700028dfb0029b80200700028de0537004002c7051bf3889029b80200800028de053700400737
  | 8, 0, 2 => 0x14960181402006051bd12053700400888001b0de05371e002007000c8de0537004002e700000d86f029b8002e600028df9c029b802007000001403028052800600028de6e00838000b7001b0de0537004000b7000006e6f029b802006000001403028041c00600028de6e19804000b700028de6e3c004000b700000146f370005c0b6000001403029e0020060000014530181402006
  | 8, 0, 3 => 0x1403128140200600000de05370040071600028de05370005c73700230d86f029b80200700000000a02804000d500028de05377200200700028de05370040093700028de0537000402e700028de053700401c3700028de6e00b28000b7001b0de053700400717000dcde05370040088700028de053700401677051bc0a6e00800400b8051bc0a6e0080040e4800028de053700510207
  | 8, 0, 4 => 0x146f029b8402e600000006c018140200500000140302b480200600028de89029b8002e700028de0537004400b700028de053700440e47001b0de25029b802007051bd120537004000b800028de05371000220700000000a01804000b500001186f029b80200600028de89029b80288700028de2537004000b7001b0de052e9b80200700028de05370005c2c7000c8de053700400887
  | 8, 0, 5 => 0x28de6e00800400b70000014070181402006000c8de0537004000b7051bf3805371e002008000001403028040020600480646f029b802007051bc4a05370040020800028de89370040088700028de25029b81c00700028de05370041c207051bd1205370041c00800000d86f37004000b6051bd12053700400b7800028de05371e002207000c8de0537004010a7051bd1205371e002008
  | 8, 0, 6 => 0x146f449b80288600028de053700400b77051bc4a89029b80200800000d86f2e9b80200600028de05370cc02007001b0de053700400207000c8de05370041c00700028de053700400e4700000d86f029b81c006051bc0a6e0080016938001b0de053700400a9700000146f02a9802006000c8de05371e00200700028de05371000200700000646f029b8002e600028de053700400a77
  | 8, 0, 7 => 0xd86f029b802206001b0de89029b802007051bf3825029b80200800028de6e00800080b700028de0537001102e700002526f029b802006000001403028040004600000146f37004400b600028de8937004000b700028de05530040088700000000a018140220500230646f029b802007000001403448140200600000140302804000d600000de0537004009a600028de25029b802207
  | 8, 0, 8 => 0x230de25029b80200700028de6e008001693700028de6e008005c0b700028de053700400f77051bd120537004d0008051bd1205370040020800028de05370044107700000140302804002e600028de05371e00004700000646f37004000b60000000320181402005000c8de25029b80200700028de05377a40200700000146f129b81c00600028dee5029b80220700028de053700594007
  | 8, 0, 9 => 0x28de05370005c0b700248d86f029b802007
  | 9, 0, 0 => 0x51bcdc010002d800000500c0a01002828de25029b802007051bc0a6e0083800e0a37814dc7800801c000a37814dc00173028de0537004000b7051bc0a6e0080110e0a37814dc01000b9c003237814dc01003028de05370040004700028de053700440c0a37a240a6e00801c146f029b80200103800d86f029b802006
  | 10, 0, 0 => 0x146f029b802006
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
  | 0, 0 => 0xfffffffffffffffffff6e02a10b0800fffff80f843fe00000001e000000078fffdb80ffffdbe1bffffe03ffffff86a92c278a842c21e152495fd58c49679
  | 0, 1 => 0xfffff80ffffffe1ea4b0802a10b0800000247f0000241e6a4b09fea10b0879000007f07bc01fffffffffc00000000fffdb80f843da002a4b981ea10b9801
  | 0, 2 => 0xab6feffa9cefe7fc00001fc00000078000007f0000001e3fff6fffffff6ffe0000000000000002a4b09e2a10b0800fffdb80ffffffe1d52495fd5ef4f7ff
  | 0, 3 => 0xfffff80ffffffe1fffffe03ffffff865492500518d2461bfff6e02a10b9801fffff87ffffffe1d52495fd58c496795490100563101803ffffe03e10ff800
  | 0, 4 => 0x247f57bd19ff800001fc00000079ffffff8f843fe1e2a4b0802bffb0f87fffdb80ffffdbe1bfff6e0000000000a92c278ffffdbffaadb6a02a73b6986
  | 0, 5 => 0xfffdbfff843da1e55b4f61d5ef4f787fffff80ffffffe1d524941d58c49601fffdb80ffffdbe1aa4b081ebffb0f87fffff80ffffffe1952495fd5ef497ff
  | 0, 6 => 0xfffffff500124003ffffe03e10ff800fffff8000000000000091fd5ef4f7ffa92c27faffec3ffffffffffe10ff80002418f8018c187faa4b09feb9cb0e79
  | 0, 7 => 0xa92c278a842c21e3fffffffffffffff549250056312580400001e000000078fffdb80ffffffe1ea4b09e2bffb0ffe0000000ffffffffea4b0802a10b0800
  | 0, 8 => 0x549010056310180152495fc063061fea92c278affec3e1d52495fd58c49679000007f0000001e15b4f61d5ef4f787fffdb80ffffdbe1aadb6be2a73b69fe
  | 0, 9 => 0xfffff80ffffffe1ffff6e03ffffff87000007f0000001e2a4b09fea10b0879fffffff00002400400001fc18c00679549257f518d2461aadb6be2a73b69fe
  | 0, 10 => 0xfffff80ffffdbe1bffffffc00000000fffff87f843fe007fffffffe10f6800fffff80ffffffe1bffffe03ffffff87a92c278a842c21e3fffffffffffffff
  | 0, 11 => 0xfffff80affec3e1ffff6e03e10f6800fffff80a842c2002adb6bfeb9cb6e79000240007bc25e1bffffe02a10b0800fffff80ffffffe1fffffe03ffffff87
  | 0, 12 => 0xfffffff000000003fffffffe10f6879fffdb80f843da1e6a4b09e2bffb0ffffffff80f843fe002a4b0802bffb0f86fffffffa842e6004000000000000000
  | 0, 13 => 0xffc9000fffc9001338d2e033e0d2f82fffff80f843fe003ffffffea10b0878fffdbf8000000003ffffffc00000079549257f57bd25ffea4b09e2a10b0878
  | 0, 14 => 0xffffffff843fe1e7ffffe03e10f9800000000057bd19e1bffffe03ffffff8656d3d8050013c00152495fd5ef4f7ff000000057bd3de1d5b4f6015ef4f786
  | 0, 15 => 0xffffffff843fe1e400091fc00009000fffffffffffdbff800001fc1ef007ffa92e67fa842e61e7ffffffc00009079fffff80a842e6003f6f9dfff9cf9e79
  | 1, 0 => 0x7f0000001e7fff6e03e10f6800fffff80f843da0015b4f6015ef4f7860000000000024007ffffffea10b0800000000057bd3de1800000001ef007ff
  | 1, 1 => 0xffffffff843fe1e40000002bffb6f86ab6da80a9ceda61bfffffffe10ff878000247f07bc25ffea4b09e2a73b09feffffffffe73ff9e5524940140049000
  | 1, 2 => 0xffffffe1ffff6fe3ffff6ffefffdbf8f843da002a4b0802a10b0800000007f0630019e7ffffffff9cf9e79fffffff00002400000000001ef00787
  | 1, 3 => 0xab6feffa9cefe7ffffffffd4004f000fffdb80000000003ffffe03e10ff878fffdb80ffffffe1c00000001ef007ff000007857bd3dfffffffffea10b0878
  | 1, 4 => 0x241880018c1861b7adbe037e0dbf82fffffffa842c2003ffffffea10b6800ffffffff843fe1e400000001ef097ff000000007bc01e1aa4b0803ffffff87
  | 1, 5 => 0x247f0000241e7ffffffc00009079549257f5631259e400091fc00009079a92c200a842c2000000900000009000549257f0000001e3fff6fe3e10f6878
  | 1, 6 => 0x18c006195b4f7fd5ef4f7ff0000000ffffffe1ffff6e03ffff6f86ffffffff843fe003ffffffea10b087800024070000240055b4f61c00009001
  | 1, 7 => 0xffffffffe73e79e7fffffffe10ff879fffdb80ffffdbe18000000006300186a92c278fe73e79e7fffffffe10ff800fffffff0000241e552495fd40049079
  | 1, 8 => 0xfffffffa842e61e400001e000000078fffdbf8ffffdbffbfff6e03f9cf6e00ab6daf8a842da1e3ffffffc00000078fffffff0000241e400001fc1ef007ff
  | 1, 9 => 0x549257f5001241e552495fd40049079a92c278a842c2003fffffffe10f6800fffffff0000001e552495fd5ef497ff56d3d8750013c003fff6fe3e10f6878
  | 1, 10 => 0x7807bc01ffbffffe02a10b0800fffff87ffffffe1d5b466015ef46786ffffffff843fe003fff6e03e10f6800000000007bc01e1c00091fc1ef097ff
  | 1, 11 => 0xfffffff5631259e552495fc00009079fffdb80f843da00000000001ef00786000007f0000001e7fffffffe10f687800000780000001e000001fc00000079
  | 1, 12 => 0xfffff87f843fe007ffffffc00000001fffff80f9cffe61aadb6a02a10b6800a92c278a842c21e55b4660140046000fffff80fe73ff9e55b4f61d5ef4f787
  | 1, 13 => 0x7807bc01ffbffffffea10b080054925005001240015b4f61d5ef4f786fffdb80f843da00152495fd40049079fffffff00000000000001e000000078
  | 1, 14 => 0x707bc01e1c00091fc1ef097ff000007f07bc01ffbffffe03ffff6f86ffffffff843fe001524941d5ef49787fffffffa842da002adb6be2a10b6878
  | 1, 15 => 0xfffffff5001241e400001fc1ef00786000000007bc01fffffffffea10b9879fffffff0000001e2adb6a02a10b0800fffffff0000001e3ffffffc00009079
  | 2, 0 => 0xa92c200a842c200000091fc00000078000000057bd3dffea4b09e3e10ff878fffdb80a842c2003ffffffff9cffe79fffdbf8f843da1e3fff6e0140046000
  | 2, 1 => 0xa92c2780000001e000001fc18c00679fffff80fe73ff807fff6e03ffff6f86fffffffa842c21e152495fd400490000000000018c0061800001fd5ef4f7ff
  | 2, 2 => 0xfffffff0000241e3fffffffffffff86ab6da80a842da003ffffffc00009001ffffffff843fe1e000000015ef4f7ffab6da80a842da003ffffffc00009000
  | 2, 3 => 0x549257f5001241e3fffffffe10ff878ffffffff843da003ffffffd40049078000247f0000241e400000001ef097ffa92c200a842c2002a4b0802bffb0f86
  | 2, 4 => 0xffc9000fffdb5817fffffffffffffffffffffff843fe003fffffffe73ff986ab6da80a842da003ffffffea10b0878ffffffff843e61e3ffffffff9cffe79
  | 2, 5 => 0xfffdbffffffdbffffff6fe00000007800000780000001e3fff6e02a10b080000000000000001e7ffffffc00009079fffffffa842c2002adb6be2a10b6878
  | 2, 6 => 0xab6da80affedbe1bfffffffffffffff54925005631258015b4f61d5ef4f787000000050013c002adb6a02a10b6800fffff80000024003fff6e03e10f6800
  | 2, 7 => 0xfffffffa842e60015b4f61d5ef46786000247f07bc25fffffffffea10b0878549257f0000241e400001e0000000780000000018c1861952404015ef40786
  | 2, 8 => 0xfffffff0000241e7ffffffea10b9879000000057bd3dffc00001fc1ef007fffffdb80f843c2003fff6e02a10b0800fffdb80563101803fffffffe10ff879
  | 2, 9 => 0xffdb500fffdb58140000003ffff6ffffffffffa842da1e000091fc00009079fffdb80500100003ffffe03e10ff800fffff80f843fe00400000001ef06787
  | 2, 10 => 0x563125807ffffffea10b9878fffffff0000241e7ffffffd40049000a92c27fa842c21e7fffffffe10ff878fffff8000002400000000015ef4f787
  | 2, 11 => 0xffffffff843da003ffffffea10b0879fffffff0000001e00000003ffff6f86ab6da80affedbe1800000001ef007fefffffff50010000000000001ef00786
  | 2, 12 => 0xab6daffaffedbffffffffffe10ff801fffdb80f843da0000000003ffffff87fffffffa842da003fff6e02a10b6800fffffff0000001e000000015ef4f787
  | 2, 13 => 0x56d3d8756313d80552494015ef4f787fffff80fffffffffffffffc00000000ffffffff843fe1e00000003ffff6f86fffff80f843e6003ffffffea10b6800
  | 2, 14 => 0xa92c278a842e61e6a4b09e2a10b0878a92c278a842c21e3fff6fe3e10f0878a92e67fa842e61e7fff6fffffff6fff000000007bc01e19524040000000000
  | 2, 15 => 0xfffff80a842c2003ffffe03ffffff86fffffff5001241e4000901c1ef09787ffffffff843e6003ffffffff9cffe790000000affedbffd52495fd5ef497ff
  | 3, 0 => 0xfffff80f843e6003ffffffffffffffffffffffffffffff800000001ef09787fffff80f843fe00000000015ef497fffffffffffffdbff800091fc00009079
  | 3, 1 => 0xffffff8ffffffff800091fc00009079fffff80f9cffe61aa4b09e2a10b0878fffff80f843fe1e7ffffffea10b0878fffdb800000000015b4f7fd5ef4f7ff
  | 3, 2 => 0x549257f5631259e7fffffe3fffffffe000000057bd19e1800001fc1ef007ff000007f57bd3dffc0000002bffb0fffa92c278affec3ffbfffffffe10ff878
  | 3, 3 => 0xfffff80fe73ff80152495fd58c49679ffffffffffffffffffffffff9cffe79fffdbf8fe73db9e2adb6a02a73b6986ffffffffe73ff9e7f6f0de3f9cf0e78
  | 3, 4 => 0xffffffffe73ff9e7ffffe1ff9cffe01ce34b80dfb36fe0c000000000000000fffff80f843fe003fff6e03f9cf6e00ffffff8ffffffff800091fc063091ff
  | 3, 5 => 0xffffffffe73e79e7ffffffff9cffe79fffffffffffffffffffffffffffffff54901785631019e3f6f9dfff9cf9e7956d3dff56313d9e7fffffffe10ff878
  | 3, 6 => 0xffffffffe73ff9e4000001c0000000100000000000001e3fff6e03ffff6f86fffdbf8fe73db9e3f6f9dfff9cf9e79fdbe77ffe73e79e7fffffe3e10ff878
  | 3, 7 => 0xfffdb80f9cfda61aa4b99fea10b9879549257f5631259e400091e000009078fffffffffffdbe1bfffffe3f9cffe780002407000024007fff6e03ffff6f86
  | 3, 8 => 0xfffffffffffffe1bfff6e03f9cf0e00fffdbf8ffffdbffbfff6e03e10f680054925785001241e2a4b0802bffb0f86ab6da80a9ceda61bffffe03e10ff800
  | 3, 9 => 0x247f0000241e4000000006300186000007f0630019e7fffffffffff6ffe0000000018c00618000000018c00679fdbc300fe73c3803f6f9de3e10f9878
  | 3, 10 => 0xab6da80a842da00000001fc063001ff0241880018c18619524040140040000ffffffffe73ff9e552495fd58c496790000000000000003ffffffff9cffe79
  | 3, 11 => 0x63001800000900000009000549017f5631019e7fffffe3f9cffe78fffff80f9cffe61bffffffea10b0878a92e600a842e6003ffffffff9cf9e79
  | 3, 12 => 0xfdbe77ffe73e79e7ffffffff9cffe00fffff80ffffffe1aadb6a02a73b6986ffffff8ffffffffbfffffe3e10ff878549257f563125803fffffffffffff86
  | 3, 13 => 0xfffdbf8ffffdbe1bfff6e03f9cf6e00549257f5631259e6a4b99e2a10b9878ffffffffe73e79e7f6f9dffe10f9878fdbe700f843e6003ffffffff9cffe79
  | 3, 14 => 0x214907f207c901f7ff6d403fff6d004fffdb80ffffdbe1bffffe03f9cffe0000000780000001e3ffffffff9cf0e78
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff23f6ffff23fc3ffc0f5bfffc0fd0f03fc20f003fc083c0c81c3c84c8270fff03d6ffff03f43c0ff083c00ff020f93e278fad7e2be3d2c85dbd8cc8670
  | 0, 1 => 0xf03fc20f003fc09fc0f8083c00f8020000fc290000fc0bffff8fffffff8fff0fc03df0ffc03f7fffffffc14a00500f03e020f003e0083e4c7947eb5c7ad7
  | 0, 2 => 0xb422a009cc22683ffc8ffffffc8ff80fc03df0ffc03f63ffc0f7ffffc0fd80fc03d60ffc03f43e4f89e3c00f8020f030000f0031c01fd2c85dbd8cc8670
  | 0, 3 => 0xf03fc29f003fc0bfffc8fdbfffc8ff0fb722a9f9cf226bfffc0f5bfffc7fd7f03fc21f003fc09fffc8fdbfffc8ff0f4bdd5ff633dd97fc0c8083c00c8020
  | 0, 4 => 0xfc290000e00a03f00f7c3ff00fdff93fe78fad7febe3c0f8083c00f8027f03e020f003e0083ffc0f5814a00500f93e278fad7e2be02d37a242733798f
  | 0, 5 => 0xf030009f0030003c1b0761c14a07507f03fc20f003fc080120041810800400f4b0156f63301943dbf869fd4af8527f03fc20fad7febc3d2c85dbfbdc8ef0
  | 0, 6 => 0xffffffff52b21483c0ff0a7c00ff02fffffff6052801400003f0a40003f02ffffe3ffffffe3ffffffffffd4aff520f273cf1f31b3cddff6f8dfbfbdf8ef8
  | 0, 7 => 0xf932270fad722bc3d2ff5dbd8cff677f032020f003200803f00f783ff00fd8fff03d6ffff03f43fff8ffbffff8ff80000000fad7febffe4f89c3eb5f8af0
  | 0, 8 => 0xf4b0156f63301943d2c85dbd8ccf677f93e278f003e009fffc8ffffffc8ff804801560630019401b0061814a00500f030000f00300003edffbe7ef7ffbff
  | 0, 9 => 0xffffff6fffffffdfc0f8083c00ff0270fc03d60ffc03f43e4f89e7eb5f8afffffffff05281d41fd2c85dbd8cc8670f4b2176fce7232bfedf8be3ef7f8bf8
  | 0, 10 => 0xf03fc20f003e0083ffffffc14a3750ff03fc21f003fc09ffffffffd4ac0500ffffff6fffffffc3ffc8fdbfffc8ff0f93fe79fad7febffc0ff0a7c00ff02f
  | 0, 11 => 0xf03fc20f003e009fffc0f5bfffc0fd0f03fc20f003e0080123755818c376500fcfff60ffcfffc3fffffdbffff8ff0f032020f0033c09fc0c8083c00c8020
  | 0, 12 => 0xfff23f6052801403fffffffd4ac050ffff03d6f52b0143fe4f89e3eb5f8affffffff6fffffffc3dbf869bd4af8520fffffffffff1ff5c00370240003700f
  | 0, 13 => 0xffc0044fffc0010338c0e4b3e0c0f90f03fc21f003fc09ffffffffffff8ff8fffe3fe052801403ffffffc14a0050ffff23f6ffff23fc3c0f81c3c84f8270
  | 0, 14 => 0xffffffffffffffffc0ff083c00f80200000000000000003dbff69bd4aff5200001c0000001c003d2c85dbd8ccf677000000000001c01c1b0061814a00500
  | 0, 15 => 0xffffffff52bfd4bc003f0a40003f020fffffffffffe3fe03f00f583ff00fd0f93fe79fad7febffffffffc14a3f52ff03fc20f003fc083f6f8dfbfbdf8ef8
  | 1, 0 => 0xdc090000dc03fe4c0943eb5c0ad0f03fc20f003e00801b0761814a07500000000000001c01fffffffffffc0fd0000000000001c00000000002b500ad0
  | 1, 1 => 0xf03fc29f003fc0bc00000002b500ad00b4028009cc02603ffffffffffffff80fcffff0ffcfffffedf8be7ef7f8bfff4bfd76f633fd9c3c0c8083c00c8020
  | 1, 2 => 0xfad71eb5ffff8ffbffff8ff8fffe3fef52be1483e4c0943eb5c0ad00480156063001943fffffffffff8ff8fffffff0528fd480000000000000007
  | 1, 3 => 0xb4fea909ccfe6bfffffffc14a07500fff03d6f73b01d43c0ff083eb5ffaf8fff03d6ffff1ff5c00000002b500adff032070f2133c9dffffffffffffffff
  | 1, 4 => 0x241c8101081c41ff8c8ecbfe0c8fb0fffffff0decc3623fffffffd4aff520ffffffff52bfd48000000000003f02f0fc03d60ffc03f43c0f8083c00ff027
  | 1, 5 => 0xf032070f213209c3ffffffc14a08520f4bfd7ff633fd9fc000808000008020090de0908c4de23c003f0800003f020f4b2176f633219c3fff8ffbffff8ff8
  | 1, 6 => 0xb4028909cc0263fdbc87dbdcec87700000000f003fc09ffff7f7fffff7fdfffffffffffffffc3ffc8fdbfffc8ff00001c0100001c01c1b0761c14a07507
  | 1, 7 => 0xfff23f6ffff23fc3c0ff083c00ff0200fcdf8f0decdf63c2d37a242733798ff93e278fad7e2be3fffffffd4aff52ffffffff05281d43fc0c81c3c84c8270
  | 1, 8 => 0xfffffffffffffffc00380a000038028fff03deffff03f63d2c055bd8cc0650f93e278fad7e2be3fffffffdcef8778ffffffff73b21dc000000240000000f
  | 1, 9 => 0xf03fc29f003fc0bfc0c8083c00c8020f93e278fad7e2bc3ffffffffffc0fd0fffffff0528dd43fffc8ffffffc8fff06c1d8705281d403ffc8fdbdcec8770
  | 1, 10 => 0xfc03de0ffc03f63ffc8fdbfffc8ff0fff03d6ffff03f401b0061814a00500ffffffff52b21483c0c0003c00c0000000000008c40223c003f0a42b53faff
  | 1, 11 => 0xffffffff73bfddffd2c85d810808420fff03d6f52b0140000000002b500ad00fc03df05280143ffffffffffff8ff8f932270fad722bc000000240000000f
  | 1, 12 => 0xf03fc29f003fc0bfffffffc14a00507fb7fea9f9cffe6bc003700000037000f93e278fad7e2bfc1b0061814a00500f03fc20f213fc9c01b0761814a07500
  | 1, 13 => 0xfc03d60ffc03f43fffffffffff8ff0f03fc20f003fc0801b0761c14a07500f032020f00320083d2c85dbd08c8420fffffff05280143fe4c89e3eb5c8af8
  | 1, 14 => 0x6c018705280141c003f0a40003f02f0fc03df0ffc03f63fffffdbffff8ff0fff23f6f52b214801b0061c14a00507fffffff0528dd403e4ff9e3eb5ffaf8
  | 1, 15 => 0xffffffff52bfd4bc3f00f7c3ff00fd0000000000000003ffffffffd4aff52ffffffff0528e14a02d37a2427330988fffffff0ffc03f63ffffffc14a3f520
  | 2, 0 => 0x90c20808c4c2220003f0a40003802800000000000fc0bfe4f89e3eb5ffaf8fff03d6f52b01403d2c85dbd8cc8670f93e278fad7e2be3ffc0f5814a00500
  | 2, 1 => 0xf93e2780000e00a03f00f7c3ff00fd8f03fc20f003fc083fff8fdbffff8ff0ffffffff73be1dc3d2c85dbd08c8420000000008c40223c3f00f7c3ff07fdf
  | 2, 2 => 0xfffffff0528fd4a3ffffffffffffff0f03fc20f003fc083ffffffc14a3750fffffff6fffffffc000000002b507adf000dc090000dc03fffffffc14a08520
  | 2, 3 => 0xf4b2176f633219c3fffffffdceff770ffffffff52be1483fffffffdcec8770f032020f0032008000000002b53fafff932270fad722bc3e4c0943eb5c0ad0
  | 2, 4 => 0xffc0044fffc00103fffffffffff8ff8ffffffffdefff6a3ffffffff7bffdaf0b4de890108dc403fffffdbffff8ff0fffffffffffe3fe3fffffffdceff770
  | 2, 5 => 0xfff03dfffff03f7ffff8ff814a38528f03e078f213e09e3ffc0f5837b00d80000000000000003fffffffc14a38528ffffffff52be1483edffbe7ef7ffbf8
  | 2, 6 => 0xfc03d60ffc03f43fffffdbfffffff0f4b2176f633219c01b3763c14a3750f000000000001c000243782023137888f03fc200000fc083ffc0f5bdcec0750
  | 2, 7 => 0xffffffff52bfd4801b0761c14a005000fc1fdf0ffc1ff7fffffffffffc8ff0f4b2176f633219c024009602b500ad8000000000001c01fffc0f5bfffc0fd0
  | 2, 8 => 0xffffffff73bfddfffffffffffff8ff80000000f2133c9dc3f37f7c3ff37fdffff03d6ffff03f43c0c0003c00c0000fff03d6f73b01d43e4ff9e7eb5ffaff
  | 2, 9 => 0xfff2064ffff201800000003eb5c0adfffffffffffffffe0003f0800003f020fff03d6f52b01403c0f8083c00f8020f03fc20f003fc09c000000000007007
  | 2, 10 => 0x3ffffffffffffff8fff23f6052821483fffffffd4aff520f93fe79fad7febfffff8ffbffff8ff8ffffff60528fd48000370240003700f
  | 2, 11 => 0xffffffff52bdd403fffffffffff8fffffffffff73b21dc00000000231008800fcdfdf0ffcdff7c00000002b500ad8ffffffff52b01400000000000000000
  | 2, 12 => 0xfcdfdf0ffcdff7ffffffffd4aff527fffdfdff52bdd40000000002313788ffffffff052801403ffc0f5814a00500fffffff052821480000000000000000
  | 2, 13 => 0x481d0604201d003c0c8083c00cf027f03fc20f003fc0bfffffffc14a07507ffffffff52bfd4a00000003eb5f7adff032020f00320083ffffffc37b37d88
  | 2, 14 => 0xf93e278fad7febffe4f89e7eb5f8afff93e270fad7e2bc3fff8ffbffff8ff8f93e278fad7e2be3ffc0f5bfffc0fd006c0186052801403d2c055bd8cc0650
  | 2, 15 => 0xf032020f00320083ffc7f5bfffc7fd0ffffffff52b21480000700400007007ffffffff52be1483ffffffffffffff800000000ad4deb7fdbc87dbdcec8770
  | 3, 0 => 0xfff23f6ffff23fc3fff8ffbffff8ff8ffffffffffffffe0000000000007007ffffff6f73bfddc00000003eb5c8afffff23f6ffff23fc000070240000700f
  | 3, 1 => 0xffffffefffffffe3c0ff1e7c84ff27ff03fc20f003fc09fc0f80a3c00f8028f03fc20f003fc0bffffffffd4af8528fff03d60ffc03f401b0763c14a0750f
  | 3, 2 => 0xf4b217ff633219fffffffdbfffffff000000000ad402b403f00f783ff00fd8000000900001c03c0000003eb5f8afff93e278fad7e2be3ffc8fdbfffc8ff0
  | 3, 3 => 0xf4bfd76f633fd9c3f6c8dfbfbdc8ef8ffffffefffffffe3f6ffdfbfbdffef8fdbe37efef7e3be02d30a2027330988f4bfd7ff633fd9fff6f8dfbfbdf8ef8
  | 3, 4 => 0xfff23f6f73b21dc3d2ff49bd08ff420ce30392cf8303e40000700400007007f93fe70fad7febc3ffc0f5bdcec0750fffe3feffffe3fe02d3faa42733f9af
  | 3, 5 => 0xf4bfd76f633e19c3f6ffddbfbdffef0fffe3f6ffffe3fc3ffffffffffffff0f4b2176f633219c3f6ffdfffbdffefff4b3d76f6333d9c3d2ff5dbd8cff670
  | 3, 6 => 0xf4be176f633e19c000000040000000700000000ad402b63ffc0f7ffffc0fdff4be176f633e19c3f6c8ddbfbdc8ef0f4be176f633e19c3c0ff1c3c84ff270
  | 3, 7 => 0xfb70280f9cf02603c0ff0a7c00ff02ff4bfd76f633fd9c0003f0a00003f028fffffffffffe3fc3d2ff5dbd8cff670000dc090000dc03ffff7f5bffff7fd0
  | 3, 8 => 0xfff23f6ffff23fc3ffc0f5bfffc0fd0fff23f6ffff23fc3c0f7003c00f7000f032070f213209c3ffc0f5bfffc0fd00b4de8009ccde603e4ff8a3e31ff8a8
  | 3, 9 => 0xe0280000e00a00900204042001070d8035e0ef403b63ffffffffffc8ff00b4028009cc02600000000008400250fdb0356fef703b43e4f89e3eb5f8af8
  | 3, 10 => 0x2d00a242730098f0240080010800403c0c0003c00c0000ffffffff73b21dc3d2f85fbd8cf8678000000900000003ff6f8dfbfbdf8ef8
  | 3, 11 => 0x480156063001940000808000008020f4b0156f63301943f6ffdfbfbdffef8fb7fea0f9cffe683d2ff5dbd8cf8670f03fc20f003fc083ffffffffffc8ff0
  | 3, 12 => 0xfdbe37ef633e19c3fffffffdceff770fffe3f6ffffe3fc3edc0b43ef7c0bd0fff23f6ffff23fc3c0ff0a3c00ff028f4b2176f633219c3ffffffffffc8ff0
  | 3, 13 => 0xfffe3feffffe3fc3f6c0d5bfbdc0ed0f4b3d77f6333d9dfe4ff9e3eb5ffaf8ffffffff73be1dc3f6f8dfbfbdf8ef8f03e020f003e0083f6c8ddbfbdc8ef0
  | 3, 14 => 0x1cdc4d007cdc13fffc8193fffc8060fffc3deffffc3f63f6ffddbfbdffef00002020000020083fffffffffff8ff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 502 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 502 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 502 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 502 then wireAt i else 0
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
  | 4 => 67
  | 5 => 1701
  | 6 => 3110
  | 7 => 2036
  | 8 => 454
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xee39cc42ec8a3f36ebd03678eaebac2ce4e6d176df7b19d5dd4f1a45dc39b80bd7d9874fd7211746d5a80e98d12d6766ce2796a7c6c21c7fc2d7dc78c1b15f6fbbdf49c0bb5fd8baba15a144b8198764b6c7812eb5618a7bb3d152cab210c9b7abad4232a92aef47a3bb25279fdaa3a19edf1e559d093c68982130178ae86f2c8a25c9e487fe10e8813d5f7d7a5f62aa77dda79576e4566f6c0114ed6780583e64a1182b6212466460bc2e8f574fc225512598144f5dd7904e158bb33fc160903ee572c13d2ee8eb3aac84c83a3c21673959002637a1355d3394ee452bc8a93029f33e4c26bd6114214c6f971c61dd8014a88b71102522040819ed3f01510170
  | 4, 1 => 0xfe7c2cb9fccc6f6df7a47e32
  | 5, 0 => 0xa147cf5099cab2a0973f58b093d73320929e1a209277687091d531a08b0920b08426dc8081b8d1e080c02620801ec0f080129fa07cce2eb07c2058707814b16074c2f2c07334d41072449a10709028906c0728606752612064d359006358d2c060b59db05e1d33d05c2521c0553b3ba055169b804f1935304d4fcdc04cdf69304bd91f6049d7327048f99de048ca1750446616803fd9f0103f8e38103de89f803cf2c3603c75f2303b4ab3b03b0062c03a7a80603816fc10361b21d03536ae6031e91e2030dd0b9030d8eea02c3f75902be4aff02746c780249de100225f0e301e56f9b01ca8b3901b031b00187f06e00e2bf8500ace835009c6799002522e3
  | 5, 1 => 0x130c7dd012f0069d12d2914e124f6a3612155fef11fe81b411daf7ce11d37ed3118856fb1122fb0f10d93ce2108ac6ba10827b9910690ce0104f8221103330e21029301110252204102236a90faa896a0f94d5eb0f78a97f0f78403f0f4967fd0f3de7bc0f3c263f0f0dec330efe225e0eea92bc0ee17fb70ee0b8070eb484eb0ea509e10ea45f2d0e7c22f40e60e6410dc4abea0dbb6f110d9454e30d3b7c3d0d00454e0ce887be0ccc4be10cb4f17f0c9b71170c87291a0c3d816a0c30ba6f0c069c0d0bdc46840bcb07770bc7ea7b0b65fc9b0b6377300b29c34e0b233ce60afa672e0ac7e8830aa206920aa1b0dc0a5f37b20a5a2ea80a4945b80a422670
  | 5, 2 => 0x1d33f1841d3062351d2badcf1d2b779a1d02b8cc1cd90f0b1ccb0ec11ca4dbda1c60280d1c4ef3811c1038771c09fb1d1bb932831bb192201b7cf4af1b1377131a9472f31a72f4601a71d6dd1a5121651a2b1dc41a09c70d196e882f195c5eda19520869194c9fe319210b7318f9ebb218c1aad318a676e218a1f4f2189b72c9187fe68f1868c3aa1858a699184f27611847a554183cd1db17934a251770f657170646361703f8e016d7eded16bd946416bca09216b626a51694cfaf16234d78161d2e7d161bfab916102a67160a8600157982c41516a10c1489d76814831d7a143bc88c13e758a513e28a3413c6f88513b6b52b1392418b136c07ea131f1664
  | 5, 3 => 0x266f528e265ce64025e1ec3e25b4c2bd259a3ee3255390df2546a7ce2535341725264a3e251ea4a82517788b25098bc624f62bd024e48c87249ab327248b08e1248460d02431d13123dba0b923bc2b6923b4645523ac20f82342ad8a22fc9a8022f04c6022e4db57229ce48922987eb1226fc6f92268e616225a1880224defb72223b9232222e97e21a43238218b9f1021795d8f2165d948215b82ca213e3b11213bb97b21221c0620dd4f2320b9eebf209e5cd720858d1a20775ef020735f4f206b75ec205c2b2d205263b22040c249202b3a521fc0c07b1f4af49d1f3a44b71f29b5b91ede97f31defdd7c1dbbe3c71da8901e1d7f04c81d7e0c2b1d489734
  | 5, 4 => 0x2f191db02f0b18f82ece59702ea80e6f2e90ffaf2e8da3a82e80ce792e770f8a2e728d9a2e54b1522e3e85bb2ddacd6c2d9140db2d7c6c982d6b9a0a2d6a49642d415bd62d2e9b852d1234ce2ce389382c7685102beb38c32baed5072bad5fac2b5d88612b25a4982b05cf732af161582aef89322ad410602a948a1c2a8a0ca82a4a90232a23e3c22a189d5d29e07b6f29ba7d4729a9b1b029a099c5299cec6d29978711299111e2294ea8d428847600287dbf0e286e7a5c286cf0e728347fec2831b71a2810448627c5868627a1a068279bf444278af42a2775700c2758cc39274fecb32724ffcf27128abe26efd94726cf7cf226a2726e2683fb9e2677aa01
  | 5, 5 => 0x37a29e7d377bd1f837796000376f38413763e15b37422fff37311bd736ec88a736d8bcb536c8820336b4f5d736b4080d36ac7c3136809f6135b0f50d3590232e3580c77235736ddc35649cd0355e90a834fca4e634c6c26b34ab116334a43c9d347e38cf346832303462aebd34588cb1341e43fe33eb2c8033e06c5b33bfa16c33643c8d333f41f73319e9af3310456332b5030b32992c7932925032328ee4353279272432519d7a3231f7853214d7a731a82369318b861e3166e3793156410d31242efa312023cb30ec7c8830bb9fe2309d87b63080fa1a3065232c3055b4533018c40e3012fbf02fcdea6c2fb5b56d2facbb492fa655582f8997982f40c41f
  | 5, 6 => 0x4350195d42f5599f42d8b5c442cf0abc42c5bce6428d6622426c20d242530008424496c4421360a341fa62324180560c411652e7411291ed410e6c4c410218a24056bf5b4054f19a3fd9632a3fd36e963f87bc233f5f24673f3b5f703f1cdd813efb34903eed1e3c3eccb92b3e9803ec3e92912a3e7eab773e0d7baf3dd0cf023d73f9603d0ae5063cfe7c513ccac19b3cc6a7893cc225993c4760053c40bec93c06f5693c064cee3b49e3d63b4543fd3aef4ef23aaf30183a6a49eb3a2aa2603a22aa133a0b214a39e4534939e080a439c81342399394693923a85f39094ed638c8761738b6d6a1389a6f7c382f53a1381ad06c3812291637fdaf1437a3f7e0
  | 5, 7 => 0x4bc872cf4bc08e514b85e66c4b5776c44b2be9b14b2a71344b0e5e0d4a95690d4a83024c4a43acb54a27e67c4a1dc01049dd9dfc4961aff849188219490ab383490600064905b2d048d81bf348a20c0b487fd66a487242124844e637482964bd4801473747e3e3e047e32c6847de41c147b429e94778c30c47744b6d4765e3be47484bab47420549470c79c146f7831146f5607646e801f546df2f4946c9af7346a0d998464d42d14643e9ca46405275463cb99a4616eb4d45e26ec245b792ba457150da452e82ab44e409ea44c7082e44bc858444a62274447dd956443903bc4430d44e442e018043cf8543438ed8d243892dc6437fd81d4373c1b4437010d2
  | 5, 8 => 0x55bab03b55763414553af85b549fcbaf5479f8c7547898725460fcaa544be5e4543101e953ecf07253e458ac53c2c68e5399333c539439205351e1bc532538ae52da44d2525eb662523903015230a3b351e92faf51e189ae51d196d751baf28e516852e351520c6350e1d4c650b2e2c050a88dd8508ac8395089180d5052ca40502ea99050271324500ac8e14fb3a2344f979dba4f84117a4f32151b4f271bc54f19f1474f1817a44ede89cd4eb007b54e6572c84e3aeb0e4e12dc064d98690e4d8590d54d841b7a4d5d39f34d330a2f4d1e83ee4d01b47f4cfa35464cc9ef9e4cc81d264ca936754ca52ab64c6811164c04b4d14c03137d4bd949cd4bd43a7c
  | 5, 9 => 0x6241a26862170d4361f43a3a619545806135e03560fd5f2d60e82d52608359ae607625b16049ab3960328eee600161b85fd605155fc28c7a5f5e7ab95f4246d65ee91ac15e9ae7a75e98e0cb5e36583e5e1e1bd35e033a335df6439b5decf6425dba0e675d6014675d087d785d02ee3e5cc81bb95cc45cdc5cb401645c7ecc455c4105b95c3439be5b86187f5b514c7e5b4d73905ad92c605a4eb0545a4969865a3a360e59d46ae259b1c8a8597cd649597ab3ae5978413d58eba27d58e326a858cf916958025e0a57fbacb157ed804a57ce033656eb045056b4ce6056b4010956a906d95691152b568f305f562dd9c05624fd3e560a517355d42cd955c85d36
  | 5, 10 => 0x6abd78736a99c6626a33f75969df607569d8030569d2444a69cef3c569a30b68699af73d6986b545696c2d3c6935071268b249ee68b0293b68aa50766897df876887e068687107a1685d86b96822e60267d8312967d203dc67a159c4678845366775f911674a33e5673e14ad66de1fe866cf9c9966b30f33667a1de96641e4e36614036a65e4d84d65e44478657a71f5656b2019655fe994655ed10a655693eb65403f8465278df26506c31b64fcfd5664d589be647645ef6475c78d646e9294646179a463d6b4be63adb8b5639976166364ef1d635331316308a6e662ff30b162fd62f162f80a3862f0450662ef63ae62e0ef0b62d50a2562b2c1d16280d92c
  | 5, 11 => 0x742f8fc17428d8cf740b24f073fb4b8873eb26ba73a8a639739b727f737432897323a667732263b2730d172073058e6b72ffd6e572fa2d0a7291982b727f49a672692d99725b584d725451b7723b6aa0723343a871e0d55071bc774571af9f2f71af978171a0711b71671fe27161caba7105b2b670fab32c701dc1236fe6b6ff6fbc29e46fa2db8e6f90d47e6f8ba10d6f6f24dc6f60b4296f4d6ef16f096cd96ef53fbc6ee412116e82cffc6e57e3186e0cd9ed6dd2c6c86da9ba3b6d7864b76d53c54b6d38b2c06d2214ac6cede1266cbe9a7a6c8ad5106c59be1a6bd0f2006bcdca066bc231146ba963bd6b9599276b6b0e116b17b3b86b11bf246ac60cb1
  | 5, 12 => 0x7e0af58c7df34cca7dbe08437d992e027d932d0d7d8d981b7d7d739e7d77026b7d66418a7d0292a37c9758027c9373807c4a85f07c2c13db7c26e0da7b89c4327b88984e7b7ebbcb7b7af6517b1dc7b27b19843e7b0d33a07b035a477ab7ed9a7a7e802f7a3ac8cc7a33221f79eccc6d79ca446179a8872a79a4bf047936bec278f9352778c1c01e78b8db9f787c9dcb7867d0f97806e71877f169c77772a970775e08157721acee7714478777128b0a76f56faa76e48a377691030f764980977647a11a7621f38675d7dd3575d3b99b75b97fd475a7721175557a85754facf4754b13b67526e36e751f3d9274fbf47c74b6d5237489033374868965744ebd9b
  | 5, 13 => 0x8847b2c2881bbcf8880083fc87ff4b9587a490ca8789bed6874c4b41872666028706c4b386dd2ea086d3b92486bdac5486aeabba86aa8b57869b2423868682b88658b4c1864d01bd864c9636861c428f85d8c58c85add80c858e25378586981685852a1d856b2f32841524d583b5d89b83996fb58383a4ba83489198833077ac8326ebb98300dfbf82f335f082f2ae6782b62b27829b34958281e5fa82754010824ce17f82206707821e4dc4821c34fe815f5cb981450330813df24f813600b28113f41880179c367fdfac3a7fca1b407f8050027f6dab347f67b1bd7f450c5f7f04f76d7ef24e317ed9aa0c7eb62fd37ea602c97e5645387e2718977e1ea96d
  | 5, 14 => 0x925e39c491f3857b91e787c191d9aed291bd53ae91873fac9149136f9122950690ea1ce690cac9b990c00b2f9078a0029076c01c904513a9903309f08fcce6e48fb611578f981aa58f8b93758ee9e7fe8ecfd9288ec49cf48ea1450d8e83c7ac8e6acf1d8e2b5c888e0e77db8dff20938de987728d6e41988d69c9c88d67b9738d396fa58d21ce628cbbf1b88cb4bad18ca8afea8c7176808c692afb8bd7f3248bcd0b9d8bc701f08b58bed08b42e90a8b241c5c8ac7f7428a9ccb478a7babda8a4d5b1e8a0508f48a0244f389aef9c08995102289520741893dccfc891e5ce4890670ee88f387ac88ced3cf88ade53288a77186889e64f58886bb9e887d7ca0
  | 5, 15 => 0x9babbc029b9bae129b7a056f9b25078d9b1b3b809b15f92c9b0d7a909a9f04b79a5359999a508fd99a202bf99a1c775699c5b28899abbc7e998dc0bd997a149299634cbb995e94609931554b992ec7a599192a4098d2eaa198cd5d719897401a98917d739875095f986b5b9e98488ee797fe65b897f0855c979e8217975a6d8897394ae096e532ca96c82188967813bb967705999653744f9625796996064b8f9501d1ec94fcaff294db207194d692b394b1095294a18836949c92ae947ff89594714eb59449bb7394331d6c941d5bd393d6301593d47e7e93c2d2a093bac7319398373e938e46299349426c931122ac92d330a892beb6a692b7938292b4499f
  | 5, 16 => 0xa441ec21a415afefa40ae1fda3fedd6ea3f50992a37288a9a367c900a34266f2a30b6fbba308b905a3027a11a2c01f5ea2851de0a27c9f93a1febceaa1fe04eca1b66808a19c9c24a17c4ccfa16b10eaa16022fba1510708a14dbf61a093cb13a0658c0aa05d8e20a05cbe5ea04af345a03dd95ba02214ed9ff203029fc4d9f39fa5117c9f6de04f9f68f9d49f528af19f3f52e19f39b4e59f36a4059f352a549f0ddcb29f0a98fa9ef82dfd9e52b94b9e4e15489e0d1f739dd4a9d79dd286b59d9f20049d92a2459d5f37fa9d5642af9d3cf5d09d1f5d679d1c41279d095abc9cfbe1049cb2f2ee9c86833e9c75299d9bf4714f9bd3997f9bcf63159bcc7e2f
  | 5, 17 => 0xad2f9a45ad2457efad161acdad113e18acd16a4eacb033daaca10f61ac9dad47ac8353beac7fb9b3ac4da149ac48a43dac2416ecac00fdb2abfcdafdabe1c183abbcc074ab8c2dfeaafeba93aaf48fa5aac32c91aaa31206aa96e388aa75d894aa357b0caa33a394a9d60763a9b112e6a9a54835a992602da9710f47a9571e27a903f983a8856788a839827ca81e4185a802efc7a7f83db7a7b55f48a7b364e6a76e3a35a768c23fa764e951a764e105a75be5eba739a654a7365c8aa6fc663fa6d9bc36a6c458e5a6b1d99ba62b695ea6062047a605004ea5ebe0a3a5a7068ba5a481a3a583f77fa57e28e9a54692c0a5222851a51a9d18a4ecc4d4a452691c
  | 5, 18 => 0xb87f92f2b85e0ed2b83aa381b7ed911ab7de8fe8b7d9a6d5b789234bb77eecfcb7498a2bb741c9a8b717c861b6fc007fb6e3a012b66bd02fb6391ea9b61c42c0b60e7b22b5e76982b5e05909b5a82bdcb56ef30cb55c80b6b51ffe3ab4984f82b4957274b410ef42b3e3579bb3d3c1e1b350f1ceb33c08f3b31ee5f3b2b56458b2706266b21f513ab20df8a4b207c866b1d24317b186d299b17c79d8b122ef38b0e7e5e9b0e604d0b0d80c83b0ac2d54b0a8e9efb09a754cb07e2a70b07b8179b0395f9cb0321c10afc912c4af5d7aa8aef4c480aed8e331ae7d993dae6df202ae6c4907ae684226ae2e8304adec152fada7df74ad5a858cad4f44d3ad42182a
  | 5, 19 => 0xc26ed679c26693c6c24c3eccc24713f5c221af13c1ea97e8c183df11c1829ffec1449c1dc12ce3ecc0ee2d48c0b5a740c0aef4e9c0526f81c02d32acc0148eb9bffe2f43bfdfd8c4bfc18642bfb55a86bfb074babf7d6ab0bf4ae35cbecda2d9bec641e6bebf38f7beb7f29dbead8f68be880a08be3a470dbe118136bdaa2a12bda61ee3bd840dcbbd50c13dbd148578bd0e91ddbcb3ecc0bc460921bc3ca355bc26db14bbfec185bbf6e7c7bbe9b439bbb51256bb6743a5bb5de8c8bb1facfababc8816bab38252ba92ca63ba90c46aba80d97bba38b81eba3336bcba1d3172b9c51ab6b9a086c2b990f035b96ef96db92491f2b8fbdc70b8d139f9b89efbf6
  | 5, 20 => 0xcc47dac8cc3f68fccb971aeccb812fa8cb74fc42cb678532cb568d31cb47fa8ecaf48c8fcaf40689cae4b83acae11167cac96da6cac14619cabd9a54cabb9a49ca95a120ca2980b2c9fff6a7c9d9ab95c9be997dc970c99fc94ca2a1c93df09ac91a9927c8b07804c87173dbc845a6a2c83d7ad9c837a0ecc8175cd4c7c8b7e8c7ab06d1c78a8314c716452dc6b87151c6a8a52bc691f992c668aad3c6523e8dc5dbe5b5c5d4e25cc5ce15a2c59b1e64c5878984c56c7a32c541ce76c4df9a24c4d935dfc4650a06c42cc9c8c4224803c3ddaedec3916376c387cb69c37130cdc348e7fac327c2d6c31a081bc2ec7dccc2c226bbc2bda4cbc29035d0c272e9f2
  | 5, 21 => 0xd7aa0017d77145edd76cc3fdd7585f94d70b8d82d6d7e325d6aceb9ed6a0b64ad6499fe0d633d480d62efabdd62ae0b0d60e1ae8d5e7ab10d5cb467fd5c026e2d5b4a4a5d551f45ed527ad9cd5194834d505d182d4f83d2ad4def870d46e3ab5d4692780d4471e34d430f31cd402aaa6d3ce46c3d3937ea4d39274d9d37d7e29d35ecb88d3320cddd2d7c2b9d271b411d24f3d20d220afb2d21f0fa7d10a8829d0f24bead0c04acdd0b50e4cd08b76a7d06c4989d069cf14d04304d5d030de78cf898891cf60677ecf3d569acf18e2facebc531ace8e8842ce6dc144ce088700cdc36e6ecdb696decd621599cd33136fcd29a454ccf6db31ccdaecb2cc558183
  | 5, 22 => 0xdf2a3be1df20e724df03d5e2defc14cbdef822dededc1b47ded89fe4ded62c67deacfce9deacc289dea315b2de7dbf32de356eabdded1feddd4f1a45dd4c4932dd3191b5dd1a5b1cdce196ebdccdaec7dcc2c06adcae9ca7dc9d1659dc6a5d81dc4e7a96dc2b8115dc1f4ae8dc09f28adc07f10adc019590dbf61cd7dbf3ee45dbd78ba1dbc771c7db9fec5fdb4483cfdade5034dac0e626da8b8955da62030eda13192ad9f535fcd9f3d6acd9e3350bd9d2dd46d987af97d98691ded97b307dd95d3c6cd94feab6d94ace19d8eb8371d8ea85fad8b4545cd888416ad88397ebd86b0528d85f44e5d85a3594d84f8ea6d849d6f3d82fc192d7e0b8a2d7be2550
  | 5, 23 => 0xe8ac8824e88377dce8588af8e857de5de831c216e82db75ce81d267fe7e12791e7d74796e77797f0e771da32e6da04bbe6d4ab6ce6d2b081e66b2cb5e66748a9e64f72f8e6354694e5cdc5c8e5c60557e5b583d1e571f19be5719d95e5558c81e4fce075e4e66c69e4c6b491e45945f8e40b176fe3d6fc5ae3c05671e397ad0fe3779f22e3660cf8e3550ec8e3421086e335abfde31ce076e2c773d9e2b3d4d8e2867e04e285b0b7e27b7486e1fe8e10e1e387afe1dbfa9de16b92e9e1688dade1603f2ee1421791e0da324ee0d41d67e088dc44e087e3eee06dcfe0e064fb2ce048c1a6e01f2e54e01a3438dfd74b05dfad3b23df9c9aacdf809943df5d8f08
  | 5, 24 => 0xf1170bd8f1165f1ef11332eaf0cd4b07f0c23f46f082cdf7f0797df8f056ea86f03ea421f02f628eefeed39fef7ad2fcef7210e4ef4e5884eeed8df5eee07f1beec892bdee9d085bee873888ee78c653ee643130ee171461edfebe80edfcd322edcd885fedad2707eda25295ed82471aed2e0de3ed276690ed04c4b5ecf33b26ecc762f3ec26fa63ec08a7e1ec079b89ebc841eeeb64c06feb4c2886eb38e709eb202b7deb0b79b4eaecae58ea8d8d0fea72c938ea6c58e6ea69c431ea40c540ea0b07f7e9c7a36be9bcd1c4e9ab9413e99bf86ee992ed8ee98cbb62e965a6e8e9654243e9613ee2e93dbc06e92f670ae9030e07e8eae2e0e8cf7f6de8ae4103
  | 5, 25 => 0xfac23f3ffa5a53b9fa573388fa3cd9fffa377bfffa19ad04f9beadd8f9b6a26ef9887f08f913c0ddf8d5c466f8b7c0b2f8add897f8a50fc3f8984160f8876ff7f870da87f848c708f837b210f8330b3ff832ef6ff816ad49f79daed0f773fa80f7232fe4f7183a85f6a92ac1f694eb1ff681eacbf65c4f92f5ffea83f5fbeae2f5af13edf58af92df56ee329f56e93e8f5600c49f554850af5384506f5224880f4fe528af4fbfb21f4f02e78f4a22b51f45659bef425f8eef401aaa1f3e88e34f37af33af348b2c8f33d489df33043fff3185df0f30e2f7cf306f23cf3027367f2b18ceef29b6640f24f31c3f20a46a6f2006d0df1d04a20f1c115a2f1b0b26e
  | 5, 26 => 0xffea8478ffe32fe3ffddf501ffd21ca0ff84c6fcff64fdadff4e60dcfedad2f5fec3f879fec239dafe7bfb0efe7b1b24fe5dcd93fe118e77fe02cf62fdf597edfd9df083fd9a0212fd92b6bdfd8b810afd857704fd5d373cfd1b3f9dfc5b64cffc574715fc4e6271fc4224fcfc0f9fb3fbf28e71fbe7ff47fba0beedfb526267fb0d02dcfb050a5ffb03c3befad41903fac65029
  | 6, 0 => 0x42e5c560409142d04023ab503f85d3303f2a8a103f2a4ea03e48eec03d201c103c6254803c25c0503b69ff003ae346003ac5a49039d0c3403988622037f7f79036bf77d035ac38a0348341e0346329a03332eea0326470e02f9ec8602e646f302d6a3a902c4329202b31cc802a7c5fd0296b022028e70ce027b87e40249de10023de4a102333507022b7b6e01b70fed01b6ad1601b636a401920f54018ca4ad0187f06e017fb3df01781c9e0168a74b015998d9014718a30141cd6c01272823011c589000fffe8f00f914c200ecfee800cc2c0000b617690086b2f90079c6ed0075fbf700729d6d006ab963003df68b00267dac0011207c000e8ef6000301c7
  | 6, 1 => 0x83f868b08384231081b8d1e08115d9607fef3ca07f2de7607e4811707e207bd07dcaffe07dc368607b9952107a3e6f1076053fc0722b9df07198c070711348a07107c1b0707f4670703721306f0711806e4120e06d0971006c3490e06bd1c2b06bb609506b4170c06b0176b06a73d9e06a49f790669c17c065bdc610656572e06423bb1063bcd3a062c1ad6062117b00608aa4e060879b105fcea2e05eaea1305dd915a05d39b3d05d2e43205b027aa05a5afef056de243054f0c0a0549e5e2053941c305374f5f0535fa0905249b440521f2db0513a329050f988204e26dec04e1491c04df677904ce2bdb0491b5060482f685046d9be40461b5d8044044e1
  | 6, 2 => 0xddf49570dd1033c0da119900d98c9430d92e8f50d5b5e4d0d59695c0d56e9f30d5211520d402e4b0d1acb270d15d59f0d05f4860cf93b860cea91a60cd50f6f0ccb7bed0ca9e3770c8e618b0c2579340c153b370bd898d00bba5d7c0bb1b8f40ba9737c0b7c03930b5e4cf70b57fab30b4276a70b4115320b2a24740b1b66e30af8d44b0adf15180acdd7010a9608da0a8970e50a7dced60a5f37b20a50a2cd0a430bfc0a25cd230a1634240a1543ee0a147cf50a04239809d2bdf209c2566009bf30750987995609877d240952c7e2093725bd090c8f490905670508ef148308c15b3f08be569a08b7705a08a0b711089d3fb2088fae920880303f08770ba6
  | 6, 3 => 0x1324c1321324464b12d2971f12c23da012a1f70c128e56f9128b99c712431f70122b1ff4122744051221e03811e6ff5111e4178511dc8fac11c26e9411bc1e58119d13e111844c8e11719df2116fa4ec115ff682114e0189110ac06410f7376310cb789710cb43df10bbed511077a8a9107313c210707b58106e0dad105fe969103d934b101ac0fe100088260ff9e9c10fea2ca20fdfbb1a0fb604d80fb28dd10fa58d000f97d8170f90478e0f8ec0880f695d0e0f4967fd0f31dcf10f14600e0f11a2340f0405830ed64af80ecd5eda0eccb7400ebe60180ebe2e670eb6fbeb0eb13fcf0ea348210e877f780e6587360e1ca8000e1152850df35f0e0df0806b
  | 6, 4 => 0x1887c704187d6c92186a7cca18635d9d1861d8861853bb97183e1ce4183be7c518201fad17bd2f1217ad5bc6178bc544177e84c1177765ba17537f1317493e5817301916171dafe3171190d1170b9c2916d8135a16c3995816ab8c8d168f47951652da35164decc81649c0d6160f90811601534a15d87aeb15cf85a015cd8756158bccb4156ab26f156949fd1555724c14f869db14cb0bf014c33b4414bf397714bd5f7514807fad147177b8145b23a3144cdc701448887e1447a9c1143c004e1414f103140dcffb140a5b0c13f7609b13dada8213c9989513a7ca0c138f3c1d13873a591385e2021385b7e8136c07ea134ee4f413442fb1132fe37813289901
  | 6, 5 => 0x1d92a36f1d395c6a1d25a5671d226bd21cf3f2ad1cd42b051ccbac0d1cc85f341cbc0dcc1c9ed9971c78c9641c765db91c6f36651c5f19eb1c4df0f41c2c84291c24444d1c1aafe71be383b81bbba9e31b91e2811b879fbf1b84b2ac1b7cf4af1b5dce511b2e3ebf1b2c08711b17cc921b024d571afa557b1af3fcc31af08bae1ad751191ad5ead31ab061721a9ef7ba1a97ec0a1a8df8131a777bea1a2bde831a17e6fa1a1066a91a0b2e4119f79e9f19f10c2019df1ecb19d65c4019c3755c19bfe1f619a37f331985f5cc19489c4619459d611940b3cd190fc4d8190d0e0419065aec18e2fc9d18b71c4c18b6611318ab4a8c18a66ae8189b57de18881797
  | 6, 6 => 0x232b0690231dd471231c54f72317d4be22be960022b24b0e22a03e3a2275dcb7226f7fda225f900c22508f16224f4a54224da114224082942232109c220ba31e21ed850521ea523821c3a3b6219cc72e217d3c74216c60bb2162daee21438ec3213ef3432130f67620e6875e20c949bb20c2b35620b2c56d209e5cd72097847620977427207180a8202c6cc820212b8c1ff112a61fd87c311fd528dc1f8b04051f831d911f6c39791f452a041f3d9bd61f304f7d1f2659fa1eff3f8f1ea77d3d1e8271541e7ac0dd1e5dec081e31c6dc1e2c45041e250eab1e20497c1e1955a41e0bafca1e059cd71e045e661df76bda1df063181defdd7c1db32e831dae2da0
  | 6, 7 => 0x27f005a727d6bd9927d65a7527ce00f527af88ab27aa570b279bf4442799f5bb277629692774ac39276e07712750822427488e7c27482546273f5b5c273818b826f6dc2e26eff88e26eb630026e734f326d7b6d526cb0e3426cae94126ab01d1268fce9d2685a1772659b253264be64b262382652620145925f1fd8825bb5b1b25bb4aba25a17ed6258fe3b1258f5dbe25563b47252baa4925253c1c250cf57324fb925b24f8fca424ee496924dc611724c1e72e24b0d54a24a84db0247a187f24696abd245b91832452648c2452116b240fcdda24095e1f2402d8e523e4047123d7bae023a9f42e238cf27223730fc7236dd296236d4b8b234dd655234a94f0
  | 6, 8 => 0x2dd54e4b2dd3fb592dc5685a2dc19eb22db2bd062d7f3b4a2d75dee62d6441712d4e86c22d4a632f2d3508c52d1aeff72d12f7672d1192732d07403a2d04a6982cd7fff42cba04a82c4d04d22c30b5372c2324372c0371ad2bef44542beb38c32b94568a2b2e8b242b27e4262b2180712ae5e5982ae49f1f2ac5d0512ac3178a2ab377e42a8fd21f2a873b952a727e5b2a6757072a5ce6e42a456cce2a381d7a2a3282ec2a14fac02a08dd2329f4ad1529dcb45e29b8c38b29a80ecd299c3229299053a7296128da295f47c128f9c36c28f975ad28f0fe6428e4ac5128dc90a128cf140e28bbcd0a288cb3aa288252a7287358df2858088a285350d0283d6e18
  | 6, 9 => 0x32b1fb0f32827bef327665de3262439e3247b6ee323fcb99323e5da73222d09e321a05d13219e7943217d9dc3208cc8e31f2679a31f1015c31d6488f31d62b2931ba0a6131b5a8b231ab24f031aa579c318b861e312023cb311a406331183ee7310ec4e63100141530fe12b330f8d5e330c535d330afa3e6309ea8dc30713d8d30666b65303356213002663c2fe809d62fe524222fd99a242fc2cd1c2fbc62b12fbb0c992fa7bf0a2fa750002f910b522f7543702f5108ea2f46ba0f2f4544b42f4121272f25a7f02f22e05c2f1032042eeee79c2ee856cb2ee513202eb1f7772eb1d7612e69e2cc2e6609952e6056812e5d36e72e41961b2e3276052e0247e7
  | 6, 10 => 0x37f6b5ce37eef8d337e0f99a37ccb21937c4cd8637c402e037bea0e4377bd1f83772557c376288823761b44f375d101437529e3b3731358e36ff6bb736b29bcc36a1c7be3662a9913658a891364c55f73638b7bc3630ae853625fae43624370a36236d033612db5635fd50bc35fb963435f05e7335eec97d35da76c735caa37b35b5c74c35a8290f358cd249355f525035388d5934fb7d0034f9c01d34cfa51d34c751de34a1aa6e349e1dc534968c0f3482021c34702ab8342e55473429295c34096d2633d72bb933c9061633a7379433a56814339d9090338acaf13362a73d335c961f3359ddac334a93b2334342a5332cc543331c9a5e330c0d5432c3025c
  | 6, 11 => 0x3e033ff73dfd4eb73de435803dad0bac3da065463d7e1c993d6658d63d53b07d3d51cd053d23b2123d11dc783cf04e433ce23a1c3cdb646f3cc6a7893c9292743c8d3f9e3c81da333c79bc943c3e7dd23c0daacd3bee0e533bea73be3badb8bb3ba3de963b9a82323b8a719d3b7e63273b4907633afa28353ae725fd3ad204683ac2c1503a9af2043a63dad93a51b1903a135dd439fbe2ef39e2afbb39e0668239dde0ea39c2f82939b51a5239a646803998f5bf39532e7039503c79394635ce3945fc51393e2483391521d53906d4e438fe32ad38f46bb138df6a1e38c68a8738a6759d389a55263877723438591bb5384c0c093844451438352eaf382e9d77
  | 6, 12 => 0x428d2d3f426554bd4263beb9424496c442327c6a4231626b421b2b5f421773514214a8f541f6db0d41f5029541f4900341e0944e41da83c341da3bae41ce5e4741cac26e41c8b21c41b7338b418a93404188868041833ddd411f1d1c40fb800f40f7f04540f7932e40edf83140e0b62840cb8f4d40c2972b40b0e3dd4080d28a405a81e14054f19a40517cab402bbdc64025c3283fff89893ffd47673ffbca793ff201d33fe0eb6b3fcf4b4d3fac4e973fa5ac593f8021933f5c3af83f35b1293f34fb023f31b4423f2aff143f219d8d3f19921e3f0b3c833ee1edc43ed092193ec5f5ec3eb6086f3e5d66f23e5d17b13e5528a63e46ab363e43a7133e278808
  | 6, 13 => 0x485c822e483fceea4838eb2648324275482ffe814818fc3048127b9347f98e4847f65c8847e32c6847ab55ff47846060477f13554760a8ba47537726474ca5164735960b473227ec4727ecd7470f6ecb4707727446f7831146e3b14146b31ce546ae7c944681c9f14651c7b44651c7a1464f834c46393a71462c4c4545df2e7545dba27a45cfe6ea45be0f08459a1573457755ce453d4a4e4513bcf74507052d44b9b6e3449f5909449bd82e448921bc4476fa08445fc1ca44424cff44240cf043e0c82343e0180043cfd022439e8e32438fe8f04381bcc3437382fc436dcf80436b88a4435d30a54348e6bf43388b0c42e6240e42ca15d242adfd3f42ad9c65
  | 6, 14 => 0x4e3aeb0e4e35d1e54e269e6d4e1acc9c4dffaeac4dff6b924de1a1004de003ed4dda973d4db0844e4d928b254d7f14734d31fc0d4d01876b4ccc42b94cc9ef9e4c99d3584c9112be4c7a7e9c4c6489f14c5ad0444c44d2b04c33a2b24bfeea934bfe105f4bf296004bf1430e4bd80e794bd43a7c4ba974694b99b7db4b992c3f4b589b5b4b5105aa4b23a4e04ae37a574ab2aba14a9a47694a9852984a9288d84a7b14054a76fa774a5e62024a48786a4a19a0e649f35f2749d9c50e49a4ba1c4955163b49504eb44944d58d493b4e3f49398dbe49386618492e513d49268fa14904b99848e7649c48e58c7a48ddfbc948d68dd948a0d0dc48724212486362b2
  | 6, 15 => 0x529299bb528deeef525af63c5233edbb5231a1cf521811cc5215e687520e724c520d948351f4736e51d8ffb751c5c12951af50e3517fab89515524c551304e16512d64cb511f6b9b510eb4a150ee370550e4481950e1d7ac50c319e450b372c750aae02d50a904835096a7be5088e5095088932f507ca612506988b85059fb93504fa781504884a8503b3bd85009f5384ff35b014fec5caa4fd903b54fd2f0674fb3ff614fb134094fa14ac54f7021bf4f4c30754f43a8c14f3fd3394f2efcc44f2e84284f262e8f4f1c93914f19f1474ef86b734ee75fd94ee070124ec67ca74ec2e2d14eb10a3c4ea685294ea423a14e9d08514e8e85424e875dd94e84fb8b
  | 6, 16 => 0x57a37ed2577e0756577cc6c6576f05c55722763f571c58a35709a7c656f1a40a56e7370a56e32d0d56dac90256da6361566bbf4356676abb565870255656bbd156348aa6562ebe72562dd9c0562c0ed85611519156043e9a55ffe52a55d18dfe55cfaa4c55c85d3655c58c2355b1acb255a3b6a15588e0b155766e08555a4efd554806b35531b9d65516594a551635ad550f6adb5506fb8554f85f2b54e3a07254ca025c54c7bd8754b386155483357b546d9d4d54699dac545b8d6e5450ce925440b4b853f98c6c53f6aa4a53ee95aa53e7155953e527d653c2c68e538fb01b534cf4845326806e5321809252e402b552da44d252d6cfe352b9ee0b52960d6c
  | 6, 17 => 0x5dc8c24e5dc6bde55dc4ca215d7623665d71e5735d6f8b195d6520235d5faf5a5d55c6685d0d031e5d0bd9215ce040925cdb44c55cba73b05ca8c0365c8fd1395c77b4a85c76853d5c67beac5c5f18465c5a75315c438a415c35a2f45c10f0005bf0e2135be409a55bd62e415bce51b95bbb53775b5d42465b514c7e5b4f37d95b40b6ca5b2d4c1b5b1070345af4b7775ae4d49b5ac3b58b5ab0437d5a9f21e85a7c18135a6a04c35a4969865a2f56b35a28fa3359ed3fca59e4d5da59d6dd1459b9df5959ae5da459a8335a599baadc597cd6495938701d5917d33858cf916958b9507958a0e317588f428e5860b8685815dd9d5814b0fe5806621d57faf2d8
  | 6, 18 => 0x622ad93562170d436214a9e46211c51a61f8293061f3466561e4a71f61dee9d961da81d361baad1161b3b40561acdc2d619bc9ca618d3a77618450a0617c6827616cb31161697da3616287986148c25e613209216109efe76109860a61086b3560f75ac760e21f4260de477360dc7b0060d1214e60c7bc1e60bab0b860ab0507609ad346603580b46033d37f600638c06001c3f15fff661a5fe28d2b5fa0ff4b5f93786b5f92b6565f8f336d5f6ca1555f5c948c5f5347ac5f3f074e5f3c4d2a5f398f5b5f0756a45ef863405ee8ea7a5edc57ed5edc136c5eb8f5ea5ea0b4625e69759a5e370a025e2168e45e093bb05df33ad05deb348c5deae0865dcecf72
  | 6, 19 => 0x68ab9c9a6894ca71688538626865c01f68352ff2681f8a43680ffa21680e2af767c626cb67ad501b679c46886770d14167689cb5674e119c674b9f2f6737d35e66f8b02866bcb3b566ae9f546698ab3b66883464667bfd8266598d4066176bd166149a1d6611f69f660d41d865e18b1265d5f6a165c84eb565c58ff265b9a43265b53e1565a750d4651fa28d650762a46504138e6500126d649ace456466ca10644993fa643207ae643004e663fbfcb663cd96db63996e6e637679a3637115476365f149632d5a6c6306d00063031e1462e3072262db0f1962ba083162b5bcb062ab256d62a6e149626dba4c626d1c83625bca926252a9f56240e65c622cc07a
  | 6, 20 => 0x6dba6bc86db187f76daa98e76d919e146d8099896d753e126d60f0766d38b2c06d02963c6cf2d5036cd4621f6cd187d96cccc6c86ca51f176c976a6d6c6628b16c58f3376c4ca9df6c3ae9046c351dd06c329a0e6be9061d6bc2ea4b6bb68b8e6ba986f06b87726d6b86494a6b6f54676b632f056b61e2476b3ea3b16b36c0be6b35f6656b26cfd06b17b3b86ac60cb16aab34346a8db1466a7aa9546a79affe6a59dd326a498d116a16bd8a69fb7b2b69f458fd69d9f24a69d6866769d6547a69b9b56069904ec9698fa20f6965d896695fd1c269468df8693eb2f16922860e6919772d68fc10e868f26dd068ecc8ee68eb5c3a68e9d9ef68de2e4268c71a4a
  | 6, 21 => 0x736b53ea7367f7e573519aed733f931a732be093732a3cce72eabf1d72ea2b8572bb272672812128727282d7725361e0723afd4372265283721517c47211f7a67208000171e3c32771c45a8671c31878719c59db718729cc718205ae71791990713103a371118451710ac8687107c77870dc25dd70c4019870be1ba770a6e369708ff03a708a64fc704cd446702bba01702adc386ff2b3e76fed3d716fd1cbfe6fc201b46fbc29e46fb1af3c6f9bcffe6f8442d66f71c2726f6097fd6f320a186f14988f6efd2adb6ef0014a6ee899216ee3c0a16ed592836ed1efb56ea9d9326ea5be496e90db0a6e7f82286e792d746e3b45bf6e2856de6e2544866e1b8e7e
  | 6, 22 => 0x785c72d478495860784823a77843e0337842bd6e782b4eb07813eb8478099ec677dfb05877c6c57d77a4900777953407775415e67741640b773526b1772a9bf6771438af7708fda376ed8bbb76d7108476cf1af976be66b076b66fa076b5581e76ad6e7176a1ff23768ad168767c1253766edade7668c1c2764829e8763dfc41762d21b076275155761f131275feb9f575baefa475b54b057583ee0875652e80753cefdd7532c8b57518e318750a280374f26fbb74e11dca74c5fbfb74c3b18b7497185274695589744386d374166c8174135e6573fe02ff73ecf20173eca25573e7be5d73b75c5973a4718f739c7cf773905166738645cd737d06af7376f396
  | 6, 23 => 0x7dfaa8cf7ddc03247db5f9197da659937d9d06f07d9c46647d9522967d90edb27d76397c7d6ad6447d4e3fcd7d39355d7d18a38f7ccfb3277cbdfc177c86ff4b7c6cda1d7c61c8bb7c39803b7c2b05b97c2526de7c20eaf77c2025547c015d9f7bf026e97bb44e9d7ba7d9467b86d1db7b78dd327b3fbefe7b223bf27b1a6d097b05093f7aff764d7af429a47aee8f067aedaf697ae356247aba832a7ab21a387a56e6747a14e1d07a04cd357a01335f79fa55cb79f5bebb79d4bf7d79d3f82a79d05c1679b81a4c79a78b787968d8b27954650f7953e46479536ab1793bc86f790ef0b778e0639478dedf7178da5d3678bdf2d8789ce2ed7863c769785edbe0
  | 6, 24 => 0x82f2139a82c288a982bbbb9e82b5034182abe1d98263cbb882603ae1825abcef82544d3b8215ee1b81e7576781dbffa581c2f36781b6b62381a0b97881988de0818bf0d3816d0f00815b3a9f8150d62f813f80ca813469f3810ceddd80fdd74280e3e82880dbde5180a6ccaf80a0dfb58094d00f808de64280854553807e16388072ed8d806286688057081780551d02803b48788030c070800dc5d080090b597ffa99717feb91f37fdb96f57fac90327fabeddb7f9f7e1c7f9d79b37f9d68a97f7fe5bb7f73f5567f44303e7f35e4b27f2bbddc7f2543247f2100ca7efcbe127eee69037ed26e517eb8d21d7ea87e627e9758557e849ccc7e77b8bf7e1e86e0
  | 6, 25 => 0x8798b6c08783204b8781dacf877c630a8763d5ad8759faf887391fbe871e4cd2871da21e86f0d25e86edd37386e53bc786c8da0b86b3ec198698f05f868abfc4866db81c863deedb862ad3958608c37c85fdcb5585f0a72285d8044e8578869c856b01ac8561caaf853ff52d853ab5ee851dee768514b40884d9fb6a84d7e86684d06f9f84ce46ce84b6c45b84b2344b84b1cae7848a83df847fdefe84636d9f8455986a84457d7f8443b65e841c896884122ed28411301b8406cd0483e8129583d6ebe783ca925d83ae599383a3063f8397a8418389a9ae8373aa1f8348799c83436edf83394366832eb3ed832c36a18325dd97831d5a228317130782fe75aa
  | 6, 26 => 0x8ccb8b058cb50b7d8cab969d8c7e01598c6dc9b88c258bfc8c0b847c8c0977948bfc9a288bd56eba8bc1aa3c8bbe85138bb7a5098b9b82898b97309d8b88cd5c8b368d908afdf86c8af889a98abdb7e58abbd14d8a9ccb478a917d698a8b95b98a7609e98a5218428a505d4f8a39b0fe8a14ca358a0bebc08a0b178d8a094c7d89eac11e89e6b5ef89afef2e89a7c6288993d7a68954087389527fd389460dd289206f7e891d0f25890409ab890058ad88d6f2d888bfd3fe889e64f5889c13fd887b89c0883daa62883a1f8688332467882cf36888272ad88825b57d881d4fe08812349e880c8fed87eb405887d7cd9b87b846e087b5693087a302b08799ecc3
  | 6, 27 => 0x91c5e2d491b0308c919a4e6491886b0a918373e691807bdd91728bcc913e629c91342822912295069119b0239116b6e690ff6e4e90f9298090c0e84590bae3ef90b4576e909faa4f9084f017907e47c9907b8344904513a9903aa05890347c8b9023074c9021999c8ff1c3038fbac7af8fb206cc8f9127968f8859708f7d3bd18f6b79828f6859e28f35e3838f2f69968f227a8e8f1c1f318f088b748eea30ee8ee61ab88ed27bb68ecff8c08ea843a78e9638158e953daa8e7bab638e781faa8e33c1638e2522cc8e1408228e0c48108ddf49698dde846f8dc3370a8db6bf2c8d4d85b18d39ead38d1f43668d1a72908d031a598cef376a8cdb0d638cd33eff
  | 6, 28 => 0x96ed14af96db57cd96d9e7ae96c0068f96abc83b9697820a967446f39671863f964b7945963a8b8496389ae89635edb09635d02a963526b896313339961a42a19612d1699602188295fb16e095cc01d495c7a5fc95a4f0c095a4ba8b95982dc0956db06795670d34956098cc954451b2953d6b7295345da6951eee9b950d445394c8de0c949e225094897b68945e80419416927a94018f9893ebd39293db184293d1aa9193cc437293c4d40293bac73193a24f00938cba049387a3d09375d2b2935e02159358c17c934fd55e93361283932b3f0a9324a9809320987492e93c3792b4499f92af272b92a9a83392a05ee292a04bcf927b71629223901491c6fafa
  | 6, 29 => 0x9ba106c19b8e6e089b85abe59b5c46109b4044a49b25078d9b15f92c9b13faa39b12843d9b0edecc9afb9c289aefffca9ae229079ad9f2c79ad7fca99ad1c1c69ac9f19b9ac4ecf99a9f04b79a6d56299a62fa429a3aac769a2a77679a2506b99a19c35a9a0e4c489a024bee99e4cb5d99bf989a99b77e0299a7222c999b5ef799853a229977e4cb9972ff2c996b96bf995b9e0f99569214995177059939f6a299299481991c69c7991b83be98e4b8dd98dffa5298dd2b2198c4478998b426e49882dad49875974398684e519814b80f980644b797c1c6b497acc0af97a0d2c7977ecf639767ceb89755c2d7973c66b59723f9169722ea2f9703c9ee96fb3c39
  | 6, 30 => 0x9ff632859feeb2fd9fed2e399fd773059fbe15359fb3bcd59f9e14879f8ed2159f8b34bb9f860d459f7d76959f7306189f7302329f6de04f9f683cb39f67481d9f5892379f4425629f4257669f3274f69f31e0bc9f13cee79f0adfc89ea807649e9b5ded9e81ed609e7b4f7d9e5b2f2f9e37f1899e1381d49e11b07b9df3ec3a9de18ce69dccd3d09db811019da48aea9d92a2459d90bb7c9d8fa6269d71ef4e9d6f6ec19d5cdc739d51ea079d513ef79d3e925a9d2213b59d13f6189cfda3c19cd6321b9cd5b0879cd0c3909cb443f29ca352589c913ef89c7059b99c3e81cc9c30eb5c9c2da7469bf9b1f29be2a4009bd848e59bcb64759bb655f79ba83c8e
  | 6, 31 => 0xa476ff29a470589ea464435da4511b6da42b9d24a403425ca3f72c2da3e2d84da3bc70a7a3b7991ea39d2c6ea3919741a37f1264a37c4850a3776e01a36212b3a3620ebea347ef54a331f66da32ff449a32fba55a327e087a319aac4a3163c98a312664da2e8f696a2dd6240a2d17ddea2c8718da2c3d314a2b7cb9aa29d26b3a28c5e70a2851de0a2779b83a2611cd0a235eb15a233c038a210ca02a20a54d3a1e16bdfa1b88aa3a18001b3a1742477a165a1e3a15eb570a15ab5cfa156a189a1435a8da1203fb3a0f94032a0efe3cea0cb95aca0c7b7c3a0adc2dda0aa7604a093cb13a081136da05d8e20a03ec977a0153735a01298b5a00eddcfa00bc1a6
  | 6, 32 => 0xa99e5491a99d71eba980e95ca96ff1cfa93f3650a934e2d3a92935e8a9172cdea8fa3d0ba8efa480a8d3fb94a8be77e7a8bc2b22a8b29241a89f95d9a8948651a836b3e3a82ef85ea81f9849a80808d3a7f1e4aaa7e5ec04a7dd342aa780d7aba7716b7fa7653168a761b99ba739a3b5a7215160a7017d32a6f4aa44a6b946dfa65196aaa64359cda632e3f0a62d8683a6225d2ea60a83cca5f06ac6a5eac8efa5dd88d2a5c846a3a5b6e7b4a5b5fe75a5ae5eaea5ae14c8a591dec4a58c0576a57abd98a560657ca5518991a53f70aaa53145a4a51fb969a50bba88a4f66adaa4d9b6afa4d30e23a4bc2556a4a95d08a49acca0a4931e34a48f4546a4799d08
  | 6, 33 => 0xaddddfc1adcd0e94ad8beb69ad78550ead75e7d7ad74aaa8ad5d4fe1ad5a858cad4c3c97ad4bf438ad489522ad44d4c1ad29bbf6ad245454ad1d7f8eacf88d8facf77bc0acf0eab6acebcf90acc5fcd5acc0dce5acb81229aca9803eaca690acac9786efac8f26bdac8353beac7711ffac646f71ac5acb44ac426a81ac2d654dac26aeacac0c9e8eac089eedabe1d35babcda861abbf49daabbd8f91abb884e8abb369bdabb017c5ab932ca0ab6d8074ab1dfcc8ab125d0caaf26a15aabe3649aaab3a76aa94fa13aa8b97efaa7b2017aa7605b7aa52be21aa28827baa10bedfa9f3377ba9f1e489a9f027f7a9d38eb1a9c9c5f2a9bd0a91a9aa4f31a9a8676b
  | 6, 34 => 0xb37a580bb36a1440b3603eceb3452bc8b33ebc74b30ffbaab3096afcb2fe59fbb2e2e158b2e011feb2d5b7b9b2d1e163b2b966d8b26a3f27b25cc63db25a5d4fb2482065b243686db2415633b20fac8ab1f8556ab1ed6638b1c17921b1b733f4b1b1a561b1a4eb85b141b8b3b13aac1db0ed14d9b0e18c9bb0e05dbeb0c0ecbcb0bca455b079067cb064abaeb05ce771b026a2c4aff74286aff514e9aff2a2f1afdf832aafd73d3fafc5d95caf8f9b3baf73bd48af65cb98af516fd7af46c0b8af23f3e7af078122aed7fd00aed5114caec7fc68aec37628aec30c4baeb7b1dcae57291fae50b7adae2a37feae27839eae09661fae0868b2adfa0a63addfaf7f
  | 6, 35 => 0xbaaaff4ebaa6c990ba87f881ba6206ddba4b6372ba298692ba000ee0b9ea60b0b9c551e5b97b5b93b955a762b93fffc0b9377260b9132283b90cce29b8e053b1b8c9d35bb8a91f4fb89fc363b89d8328b867916fb84cb187b8274bdeb82228beb800ff14b7eec495b7eac4f4b7c07a55b7b45c02b7a77b89b79c4c57b77ec969b7434dc9b714987eb71146ddb6d494f9b6d48b46b6d2951ab6933a54b686bea0b674de1eb6628cdeb64a11f3b6392260b6019b88b5ed3c51b5ca80d0b59b8fd0b585166db53d06d6b523fb0ab50c32f1b50a7118b4cae236b4c9dc78b49057cfb4845e60b47dcf17b471f52db4683f55b3fd26d5b3c326c7b38d9262b386ec5a
  | 6, 36 => 0xc00ea9abbff205fdbfdfd8c4bf9d4968bf918c54bf7de0c7bf6144e6bf3fe026bf3987e9bf27d1a2bef10c78bee922cbbedae950bed8192fbed58030bec7bdb9bec685c2bebd2cbbbea4c31cbe9bc359be76fc74be5ac76cbe3df32abe312008be1f35f8be118136be083a85bdfd0734bde61704bdcb1bc4bda1270dbd95d8b6bd93a5cebd908f51bd2e2415bd1cd224bd0cee67bd01cdd2bcd2ccacbcc6bb98bcaa173fbc966501bc5800b1bc48c834bc146290bc081bc3bc05b0b2bbf310b3bbeb45ebbbdbef02bbb2e71cbba7812fbb892e60bb888d5cbb6e9c90bb5de8c8bb51f8b5bb43cb1fbb3e1e43baf16b59baeeb1dcbadd9f67bad93000bacc42f9
  | 6, 37 => 0xc4cc78a6c4cc114bc4ca402cc4a88e77c4a839acc4a769b3c48106abc47df7c2c466ba13c45bd9aec45b8564c438f52dc42bdb43c4194b0ac4056df8c3bee3a0c3b827adc3b540c0c3a52ca2c39ce476c37ea922c36ed146c3438d28c32b106fc30f5cbec2f63784c2ccbf04c2ba6313c2a0bbc1c2929acec2613abdc224d444c2208a11c214ee73c209fb3bc202d5b4c1d99849c1b7076cc1b3115ac1afd6cdc1ae2ed3c18e8f17c183f674c178dc12c15641c0c1449c1dc12fae02c11c8727c11b4efcc10f0e0bc1014fd4c0f9195bc0ef4723c0db274cc0cea7c4c0be2928c0a2a7aec0698c99c06502b7c05d26d1c040ceecc039d298c02d6cdac02b48ae
  | 6, 38 => 0xcae3620acaddf7dacad7f953cad6d79dcad15dfbcace9225cac6604ecab245f2caa9e6a4ca9533b5ca6b421fc9cd5f7ac9c14545c9af143ac996337dc9701e4dc956d1afc9408793c9371a6ec92c25b1c9187cbfc8fd2bc6c8ebad88c8c87650c8c20b9bc892bc71c8440744c827464dc7ec46a5c7ce6811c7c9dd79c7c7ec2ec7b12c2ec7ab580cc7851a7cc7689a92c767db35c757ccbec740513bc71e753cc711ea0dc6dbbf9cc6827a0dc666619ac65449bac61ef0d7c6101254c60f2c5fc5fed3c6c5fd5e6bc5efd39bc5d8bb4ac5d22c3cc5c89252c5b49e18c5aed8cac57ba0c5c5650a07c55e7c87c55813e8c556e023c518d739c4d9a9fec4d2bdba
  | 6, 39 => 0xd066c33bd065681ad05dba22d04ed6e4d0484447d007f62fcfb0dc58cfab83b6cfa1e1decf84e179cf7715e8cf6c1f26cf56721ecf49328bcf2e1151cf2249cacf087350cf050e81cf048e65cef5e9acce98fe97ce383a54ce2e04a2ce2c5b7cce2b7db3cdef7705cdd98720cdcb9f30cdc36e6ecda28413cd5a5502cd489243cd318f85cd06ca94ccfe77a6ccf4b896ccf0cfdecce56613cce5441dccdcfea5ccdaecb2ccda3f9bccabbe40cc9d05fecc94f217cc693edfcc44cb53cc25988acc121551cbff3e49cbea388bcbe6e767cb91b647cb8eb5e6cb7f2339cb67eafbcb6191f1cb5e3e0ccb5387c3cb26c78ecb22681ccb1a5710caf2bb9ecaece4a7
  | 6, 40 => 0xd7cf331dd7ca71b6d7c765c5d74aef1cd733e71dd7204281d712be86d71223bcd6eec76fd6e12ce6d6db1998d69a257fd675c94fd6663933d64f3a11d635be36d6332d63d621e4d2d61a997dd581c069d5644e30d55c88f1d545df12d4fda810d4e95dcad4e6b778d4d04dd5d4af5fd5d48f7dddd47c0319d4788a5bd44f2a72d440de4dd433820bd4165789d3ff5b70d3fe363dd3dbc8fad3da5d06d3b230e9d3ac0380d3934ad9d38a0882d3787c54d36a81d1d35c9213d30437aad3006b55d2f43c2fd2eee378d2b84869d27f1f21d273b863d22b0b99d1ed937cd1d394c9d164e56ed15f91abd148d45ad1171307d1134643d10f148ed0faafb5d0d030ea
  | 6, 41 => 0xdc82f9e7dc753de9dc6e622cdc6a2e97dc5cdda0dc3e6425dc31497fdc26fba6dc24555edc1c1c5fdc10a9b1dc00885cdbfc52a3dbdfc507db953df0db893435db82ef43db7cbd4bdb76a5e2db71c6dddb69373cdb497ffbdb2c04c2db249749dafa1c1ddadd22e0dad0618cdabc5b63dab4f63cdaade98bda9e4abeda9493a4da8566aada851146da7c276fda743ef6da6d7d2bda4c65eeda49d0f2da1cdca4da14dabcda0e8871d9f8e48cd9f7a97bd9e38bf7d9e04f8dd9d8f89cd98e9f05d9674625d9617043d96112d4d95565ddd94ffb89d9046e73d8fc9c9fd8eaf34cd8d537e9d8d170fdd8b6a59cd89a0a60d86dbaefd86105bbd84f8ea6d83bcf6b
  | 6, 42 => 0xe2bd19f7e2ad3a4ae29b2641e25145f6e24bedf2e24b873be24836b6e1d78d62e1d77892e1b1b5bce1a8eb24e1974706e189c1e1e15f4d03e14ccbb0e12b8cdfe12af2d4e1244f6ce1239367e11dfb9de0e053cde0d6c9aae0ca6e74e0bd5b95e0b5ab4ee095f40de05db3bae01a9cb5dfd3c302dfb7579edfa3d809df917731df81535ddf674b1fdf630b05df61ca01df5762d9df42b4cbdf3fe923df36880adf22218cdee4e110ded33664decbacdddebcb389debb27d4deb9fb0bde9be19fde8b4242de4948c8de2aa9dede1bd295ddf3b4e6dd90c272dd80060cdd791fccdd7845f8dd758013dd671b23dd5bfd85dd1a86eddcef0a7edce1b3bddcc56daa
  | 6, 43 => 0xe7a2fc77e7944691e7859498e782afcae77d8fd1e7652ba2e75953dae754a9eee735d37be7353855e72d9bf1e725430ee6f32a0be6ef9307e6da7b61e6d5f008e6d47daae6bda1bae69e816ae6861cdee66ce577e669403ee6460f1de622fd2ce60fb0fbe60e5511e6057ab8e602b9c9e5f70a3fe5d55d35e5bfcaf8e59cf5e6e58bfc8ee583c1c6e5817500e567d720e5417aa8e53e5f6ee53d87d9e50241dfe4e4a4c7e4cdc76fe4ccf352e4c8f23ee4bdcabee48c5d35e418118ae3eee613e3dab8d8e3c1603fe38b0215e389cd28e3668076e354687de33f4fa2e332b5a2e32d1523e31ce076e2f6f1b3e2e40396e2de5772e2da9ce5e2d33c30e2c773d9
  | 6, 44 => 0xed40a1f4ed239df6ed156b09ecffcc56eccd6f99ecccdfa5ecb0c3aaec982b4fec8964c4ec8467e1ec2edfb6ec2636fcec14b570ec0971e8ebdfeae4eba7865aeb9ce958eb8c7610eb865a11eb82ad8eeb7adbc3eb61dc36eb1b140beb17b0aaeb0edf58eb0adb1ceb06c77feb044793eb0425e7eaf56415ea4ebd66ea2f5d06ea28da72ea277359ea19b40cea0e6685ea04173fe9db0dabe9cd2b9ce9b4f0c8e99ea7fce99917fae98684dee9468b13e944ab15e8fc4344e8f9cae5e8e62a5ee8dd86a0e8d816e6e8cfe4a1e8b27b6ae8a6a49fe86c74a3e85b22b2e83b87afe8257276e81c8083e80a176fe7e867cde7e6ceb0e7de8cfae7d644a5e7c6b1e2
  | 6, 45 => 0xf245759af23475f0f2339f3ef230856af22592b2f221ca1bf1dfbc64f1d04a20f1c1f3b3f1b0a079f1b0928ef1803cf3f17b1aeaf1727818f16214b0f13d08cdf13727ccf12e38c6f11332eaf0e113eaf0db4a33f0c4f7dcf09c66d6f08e6c35f071605cf06aacb8f04e3c22f048d1c8f02272c5f021a05ef0210c6cefebec61efe7f598efe6df05efe5628aef9aefdfef97c3d8ef89192cef7745bbef6a2bd1ef585637ef540c93ef312085ef2c9bd3eedd8662eed53374eeb2c673eeaf815beea96a0fee8d4b04ee873888ee49f4b4ee477c0eee05faa4ee05a94eedd0eb5cedcebd76edc8efe5edad2707ed8f8122ed781085ed633e23ed5242cded4c0656
  | 6, 46 => 0xf7f1be0bf7e92628f7e6ee25f7d6a302f7b9124ff769f7fff74d7eecf74d6abaf73814baf71b7532f714a76cf6f5b135f6f27f9ef6cf8829f6beae3ff66c1882f66a86aff66639abf66337f8f6593469f6374b34f6261e24f61cc1c0f60c6ffef606db0cf5fbeae2f5f0455cf5ed1357f5ebd3aef5c30e02f599043bf57bd594f57868e8f53dbf43f526e619f4f920f6f4d08a0bf4abce7cf4a65b70f4a023cbf48b28e3f4724e26f4660b8df45ded10f4518b44f43b7c54f420d197f3fce00ef3fafe34f3f43942f3dea157f3dc8b50f3d10cfff3cbfb2cf3a9f107f342aecdf341f755f336b4f9f2edfa3ef2ed958af2df9ae9f2c74c49f2bbd850f27f4f79
  | 6, 47 => 0xfc48d8b7fc39d8e6fc37d8dbfc2f1b8cfc268abcfc0e8178fbc1eef3fbb4246efb9277d9fb8b4f4cfb7a22b0fb62d9d8fb4bb004fb37cea2fb2f6e18fb1e95b2fb1d0798fb147786faec6979fae92480faa447dcfaa0419cfa987a97fa8f4f42fa83c7a2fa7f1cc7fa67d85bfa435f0ffa410fc9fa39f28bfa37c189fa04c4acf9faa3a8f9f2e84ef9e7af80f9c900b2f9bb26b3f9b1f508f99e2193f98d3709f9871283f95a5d37f95782f1f94fdeddf9418f25f9242044f91d40f5f91413fef8ff2f05f8e97a54f8d973ecf890df27f88b6c17f870ead7f8607f6cf84b1a08f8453478f8451e30f83a0c7cf8367c75f8347273f832f6e0f828ba8bf80488c7
  | 6, 48 => 0xffe99398ffc6cfdcffc58e32ffc1f4bfff6895a0ff504cd8ff36ef45ff1a1988ff0fcb90fef59a17fedaa34afeceeeaefeb6cce2fe81b4e8fe41cff2fe3ebf73fe3d4fe2fe328cbdfe271afdfe017ceffe001912fdd7442afdc61d9dfdadbc78fd5d6035fd55c3d1fd54ffb6fd350851fd248355fd17bae7fcd0c16ffcbdbe51fcb92f3dfc9bff68fc964b5ffc72ec2efc6939f4fc4d651c
  | 7, 0 => 0x56af0ba0567fa510564e0a30555b8e1055450540544cdf6050cdc2204e70ca904e6013d04de9fc404b1bc0e047e8d15046ebbb0043aed2d03c8775403b5ab9d03afd08103a5aea703a3637203a24b5b03a1c213039b9e84037a645a03773b5d0371cc9a03634e1d034547c70336fad60335143e030b7d07030ac05a028e0d260289e33c02828f6e027dd2a40264040f0249bd200248d91c0229321f02210919021f7d7402196a26020ba511020a349501cd4b6401bf50c3019520ef0150935f013916ef01271ba701189fc6010ef48d00f4ccb100d67cf900ba862900b3627700af5a5c00af072100ac675800851f7f0059d3fb001528ba00132fb40008aa45
  | 7, 1 => 0xb7f57390b77af070b61c6690b4595710b22fb1a0b22eb240b19a1d30b198ec00acfc7bf0aa086850a9cd3050a6a4b420a62d6230a1186f20a01adfb09c62c07099eb62f098ff9d70979da590972b05e09594412095799bd0956ef760953c412093426e0092fbfb9092d9a5f0922d1280918ed4008be569a08b7705a089c4a3d08826e6c08788030086df8bb086b05f4084b3cdd082b9e3d081adb8d07a2f7f2075ef39d074f29d7074d7544074bbea70749dc2007493bb107417936073ed8ea0717648106e0c14b06b0176b068d4b13068d37fe06858b010657c76006487f4b063c79fb0630021d0620bd3c05f4be1205d2cb9505cff7de05c6c8a205988657
  | 7, 2 => 0x12ebea9a12e881a412e14d0512dc3d3312d2971f12a3ba5812878f39128628ed126d78b512661cc61227f09d122362021206bfa511fbf24811e4d9b011b971d61182c6e9117b604711566e121149f222113c00b610e19142109959ad108dfb00104fb56f102603a0100b43e00fcf05c80fa62cf90f7d0cdf0f747f2a0effb0cd0ef631ff0eed89e40ed51c0e0ec4bc360eb3ce750e7b5b730e2fce0f0e1ca8000e118cbe0e1170b10dea41370de050250dcd93ed0dc1c8c70db6ae630db34ce60da20a940d8687440d59cce10d0b05da0cef95f00cacbec70c98ae110c8e99850c684c340c26d0f20c1de1fe0c00e6c10b9d51090b99db650b951c780b8e7acd
  | 7, 3 => 0x19afb9f4199d7f6019728323196926bf19689e57194a9f681944d89d1940e06d19324a891923b8f5190d0e0418691d971866712a17e758dc17e17fa417bfe6af17bd685317bc20f017bb9a5717abb7e7179290b3176707ad1747ce40173acac3171dee0516bca63a16a2410f16890f76166d2f2b162872c6161a0e2c15d61f6415ca81e815befc2915bebdd615b7d54b159b56a615554fd0154ef378152d86e3151f94c71515e2611505649714f8f9e214b7c4bd14aa2e4d149a449b145be6f11430b4c6142f34271425a52614247aec141a49b2140984d713da739713a474e1138f9406138f3c1d138d3d94138bc72e138acee91383ce79135a294c12ef13a0
  | 7, 4 => 0x1f285daa1f25bb281f1d11ba1f1adbde1f1766ef1ecad99b1ec8714f1ebdfcf91ea6c9741e9ba01f1e90cba41e56cbc31e059cd71dfff1a51df400891dd645d51dccc3091daa88951da1d8181d9dbca61d9d28b51d801f731d64beba1d53a59a1d229ff91d0839f91d03e1491cf9bf5a1ce99b8f1cc967c01cc92a3b1ca64f5b1c7cb0cf1c7c854d1c35b3981c199ac11c166f5f1c0ada321bf541bb1bdb51af1bd07d241bb7adc21ba9074c1ba8fd461ba028781b67bfdb1b5ff0ec1b4e194a1b1f182e1af7262a1af0de741ac7fe1e1ab594eb1a9f4cbf1a7cb64b1a409fb91a2448241a03d06319f944a419ed676819dee4d419d7f86119ce14f019cb9b92
  | 7, 5 => 0x25bd6d5525a2fee725836aef2579072925725a52256c718c256a2da7256512812534ac36253138dc250869ae248db16a24879a1a2485e17f2466b75c245b91832436d28224295ab62420d6e824061d10237bfc6c2371476e23514227232b07fa230f75cb2304dae022f4630822bfe14822bd0919226c7a6c226b277a22696ae82259a949224cd1a222451f2d224308e322272e9b21d6d25821cabc9521aaa73e21a1888621a0749d218095d221701c68214d3e8521356e13212bd5322118d8ca2112506520d754c920b14afe20a3974c20a238c72085e0ed20814bc4205e6b152056771b202d96911fde74591fb2e6a61fa76a351f394ec21f3289d01f2f304f
  | 7, 6 => 0x2ceb381e2ce182462cdf28f32cd0b3d62c53b2122c509aa62c002f4b2bf39afc2be357312babaa682afe093c2af98cf62ae9f80c2ac2a7712ac163562a9ff2af2a9e670e2a8e9d662a77a1e52a71985b2a3e98622a2ae8522a1e2e762a0d3f3c29b3ef0e298a9c2e297cc0d4297ba0702959a0af2935e746291594b8290c9a8d28f2496d28d62a6228ab8dc7289ae8a1289557da28847600287085772858c61b28508030283f1c4d28332cf328156a362804169c27d27a5a27c003a92773e486273c4f3c2730f4cd26efa0b326ec686426e599cc26d06c10268bbcc9268a0092266f139c265ce6402638234226144d3625f197ff25d6cb2525c57f8825c53729
  | 7, 7 => 0x33f8bf9833f263a933df079f33d72bb9338b1457336aae4a3359ddac33266cac3324423f3314d02332f7e5af32f1521b32db49ce32c69f3432c4a66332c20687327951d13277d03f32553129325139a3324f85183241c2a131f7bb4c31ceea5331c620a431c5019c31c427d731b0b551319a2cef318ad8e131226240311906543107d3ae308ead5a3062345c302d9ef33020be7a30158f482fb4db822fb4080e2f953ec82f94bfb42f74f1f02f4bd80b2f2664432f0037b12ef0ffff2eee210f2ee6a1a12ee11b4d2ebdd0072e7ade792e717f782e6a5c422e66a98e2e43c3c12db8ca292db649c72dad4a1d2d4d2e3b2d48cd4d2cfda1512cf712082ced149b
  | 7, 8 => 0x3a8e31643a7a6f103a1fbb533a046aa139fc7ef539f21f0339cda8403995ca1839737e1339688a14390f53ca38f9f1d038df6a1e38de45a838d1398338c86fa938bf35b338a48b9f3897bfdb3887ec9c3865c14c38591bb5382685c938168c59380acf4537f88b2237f723b837b2cada37a11493377f3abd376a4f69376265bc37515c20374100aa3716e95e370a73e836f8ae0a36f03f6536d40a5d36817d76365c0a18365a851b363c2f18363957f7361a69fe360f1ba735f71da635db1d2535d968a535afbee4358ef35b354c0f9d353ffe89353f8ecf3535d36d350e8d4334c7ce2534c5cf6e34a6572b349b59763497f91d347ef3a3346c53a434647388
  | 7, 9 => 0x422364c54212ae7241dfcc2541daa9b141cff26041b23f3c41b05d5f4195587e4183d82441484faf413b4e8c4121b4d640ccdda640bd4a35406589963fe1dd833fe11e263fbed03b3f8b2cfe3f897afd3efbbcfe3edfa48b3ed51f1c3ecd8cab3e86d7a83e69e9703e66e98f3e5ed4f73e51fe3b3e41d5433e3de8f53e3a32e93e19f81b3de681683dccbcab3daf55993da834923d92073c3d52ecef3d4d45463d45bb973d43831d3d21d1683d20aca43cfa499c3cd4c8553cafee803ca51e343ca462fb3c928dfb3c7eb0e93c5fea2a3c1d7c1b3ba453603ba12f093b889faf3b4601f53b1437703b0bddbf3af999573ae6af753aa265f23a9e17353a99cd02
  | 7, 10 => 0x4b6d7f204b6826694b5b0e5c4b3395384b0dc1b04b0c1f604aedf74e4abed4094a5b31ce4a4cd7ba4a3785dc49fdb9f049fa28da499c3c96499055f84988577f48deab0b4860bc6047fe246a47e5621747ad86f347a7e3e3475d8df8473c02e54712418846fb1a3646c8d57c46b29f8f46b17d4546a5aa93466b796346324d5146215e51461bc70445cd2be045bd00e6458ec015458bc1a6451648ef44f2cec344e281d044c132e9448b5842446609b644637b7c44629d154459949d442c5ec643f8662a43e12dec43dfd57c43a00a7f43662798433fa33f4333308f430305c542f8136942ee057d42e565de42e4851042bc9c694246a26b4228572b4223b3dd
  | 7, 11 => 0x53d320e053ca2f2753c56eb953c3f8a453c2c2ec5344c02b53272c7c530dd69552fe543752f219fd52da44d252af3c565270ec6c525ccee85251cf2b52504350524d11a652376a66520b52db51cea8ce51c46f6951c45c56514ab3ee512fe88d50fece0850a7d0d1509517f450948bd5507fcea0506b13175067a05650402a7e5008758d4fdcb7b84fc4320d4fb8690d4f8405eb4f680a604f5a6fd74f1368704eef0c404ec87d024eac70544eabf50f4e93dc6e4e8225634e68e09d4e5aaf8b4df6d1214d8edfa44d4990c64d3606bc4d28a2c64cfaebab4cdb17bc4cba213e4cacc4fc4c77792e4c2a04e94c0c8dca4c034b734bef9b8c4bd5d5044bc1ea25
  | 7, 12 => 0x5b4c7f215b40c3545b40b6ca5b3cc0b45ae60f985abb7be85abb753a5aa92d0f5a9cf1fb5a757c235a6c9d4f5a50d0535a4e82925a4047e65a2b544f5a1089f759d88ff459d2429e59a435c5599d925d598f6cca594ea2b95943b165590f36fe58ef94a058ec85ee580aba2257fa964e57b92c14579b647d578803025769d3f65735f67a57321eb55710d06856dbb29856d3c25556c28bb956951586566b826956337c84562a7ec356261d7e560a056355fd7d2155f262bd55e8aa5f55adcb8f5593c9de5584c675557784d6553eb09b55006b0a54fc3cd854ed09cd54e3718854d62091549d984f54955f5054617bf9545907f85436196a54148b1a53f6003c
  | 7, 13 => 0x62a0b64a6287a976627d78a4627c5413623dbc4562125aeb61ea120561bfce0461a3397a61a2638e615f6d4f61597ca7615159d76116bd4960fb4c56609da2de6095c374607fa3f66074e69c602ff627602bde8860056b0e5ffed7895ff7d54a5fdec53c5fcdecdf5fae7b465f7741105f6c6cfc5f5134da5f4dc09b5edbe11e5e88f3ec5e88e4405e7df28c5e7bfcba5e7afffb5e64bd3a5e3900465e2d18d95e053f7f5dfd04b75dbabd995db7a25f5db6caca5db46fad5da5e68a5d93c7dc5d8cf9d55d7e1c275d7c35235d470a605d42352f5d05a0265ce3823d5cafb8405c6230a85c47f1045c4539315babf8935b791fcb5b7034a45b579a635b53dfd6
  | 7, 14 => 0x69cae70769a77bb769904ec96965d89669548d24693e3acd6914e4f168eaa34d68e1164068dc1bbe68d1d60468c1954768bee2ec689a1f6f6891409b686734ab686021f6685d09e468025c1d6801f7c267e36ec267d6a2c867d1992867cb902c67c9ecb667a5dec4675c9966672c09646728c44c6722e95b6722ad0067068df5670425a966e33a2466bcb3b56683d6d5667d2304667b7230664a2e4d6608c41365f1537665cfb07265b0c90e65ac2dcb659ce0e76564da5565346d2165116e406504981964d1baa7649f79ed6482b4d9647b5c8b64762c7b64581fd064545b1d643bb9a0642a437c63de93156394632263800a70636ea70662d0210062a89ff7
  | 7, 15 => 0x7152b6dd710e37787104af0870be612170ac39d1709253da7032d0ab703255407030a2ea702982b16fd553446fa45a446f9d17036f976d6a6f37f1306ef4dcc76ee55b736edf7c9c6edcdec06ebf5f806eb1d38a6e9f61156e9604b16e956abe6e7696f56e6656486e65169f6df1abd96d9115026d7263e76d6197ab6d352b9b6d2d31186d25116d6d1f9e616cf7b6ca6cef19746cd1684b6c98362e6c57e4486c55ce416c453e1d6c41db186c0b2e346bc7b2ce6bc738476bbf23186bbbf1be6baff7ea6bab9a0f6ba8875c6b9929436b66d87b6b58ddda6b534e716b408f3a6b351b416ae3fce76a8f3b006a498d116a38ec4f6a3213056a29d57f69f45ddb
  | 7, 16 => 0x79d5e14979cc443a797257b3796641d97964eefb795752d27933f1c0791f971378ebe05e78e3fc5478de9bf3789de8b67862d689785d8f9b785978f0783b37b077c666a7778baa8a776434b2773c60ed77323623772fb0857728366e77128b0a76d15a5f76bb12e376b8026476b692d376ad33d276abcfae76a6eed2767e2d6f76795c037626ff697621cae57608c2a775d6a32674e27ce574c6a80d74b31bd774b11bcc742d675f7426831073ff88f773e4b94e73d5181073b1119373a86ee7739605b4736267717349944473293b65731d8acd731a98677319848d72e11b4c727e079d7273e699724243a371d3a02871c921ce71bad216718d56ef7162bd45
  | 7, 17 => 0x805ebc898032d8127fe457a97fd996ed7fbbc8457f89bf0c7f81374d7f7cb5047f4d070a7f40208b7f2d59fd7f2378647f18940b7f13b73d7ef9fde47ee3046d7eb5102b7ea55dc77e9d5d497e8b45127e81ed3f7e51f76b7e4c27237e38ec767e296a9b7e1ef2e07e151cff7de725347dc84efb7db284b47db092507daf3cfa7d8ce61a7d4cc2da7d4a419d7d2223a77ce68dd97cd3ad777ca79f477c9b3a417c9266867c8616337c3f68397c3b9ef67c164f257beaed477b9f89ff7b5f89e47b5ee8917b3ccdc57b2c5fb97b2108ee7adde4597ab727927aac77f87aa5b5547aa4be5f7a8a81037a893a527a81f94f7a1007eb7a06cb5c7a01335f79f15f8f
  | 7, 18 => 0x89478c3e8944bb88894486d08933d38988e7509e88d52f7f88c8180d88b6d63c88899d1c883cb618882f47c9881ecff1881a72168808037987f92ca187b6053687ab1fe2879eb20c878ae5258784622b8737a3098737715887303edc86f9555e869a89518695eaf1862d2fb3861a5c8186120c34860c2be685eb09f385909923857f377785721f6a8556d96f854e5260852326688507a47c8501bd1a84d9fb6a84a11e8a848e7e288438c4bd83f5468483f2de3883bbb9988394a9d4837a3bb8835858098356644383552f8a83354db18302b3d682f711c782c9e5be8200dc4781dc26dc817e5fd9814b08248130b34b8119fa0280b8c97c80a562518094d00f
  | 7, 19 => 0x91950952912fa40491248d7d911fadd9910d719d90f6af8390e8dbaf90d371dd90d1acc090aec5fa9042641c9040859890269eb78ff85cc78ff7c7b28ff0a8ab8fd91ed38fccc2048fc281498f84df1a8f6cfea68f2f8aec8f2a46158f0be7698f088a868ecfae948ecdff928e902fad8e46ca478e19a62a8de28cee8daf0c738d82fb1a8d7869e68d71accc8d4735db8cfce7438cd6815e8cc2a12e8cbab8b58cb5433f8c9fdcc18c8712ec8c839dfd8c45586c8c206fd08bad62508ba926698ba1dbf28b6a2f168b3b80918b1b39fd8b16173c8b04dcb88acd83fb8abc62618aae82548a7a9db88a6f4ece8a6042428a1656d289f71bb889d9397389c7447a
  | 7, 20 => 0x99e5a3ac99c2660699bcd1b499b83634998e521e98e750f0989f4104989a6e7d9851bf229836075898277e7398114af798044ebc97fc608297e36fa597b8aff4979f9ceb977aa07e974a5a3996fbb44596d72ef996c499d896a90ab6968194de967edfc89669a6099663bef3965c95899657f0fb95f421b695e984c2959ee858958ca1459578e294954815949541a225953550bd94f20c5594efa0aa94eb139f94e8795694d16b6994b51f369493f2d894611456940b25729400e2b093da0a2093b97ea493a54b629396c2b69373986c9350940a934f2dc493183aab9314676a92ae190992a6f8a69289a99a9270e190926dc3e9923924e791d7f0f091af35ff
  | 7, 21 => 0xa1de21f0a1cae36fa17c4ccfa15def42a14856ffa13e3f1ca0f94032a0efe3cea0ca5129a0741917a06bbb55a06a4f8ca04743e6a028cb9ca0240640a0153735a01338ac9fef6c5a9fc674529fb89e4d9f46e5249f4451259f0ccacc9f0c24059efc6afe9efab6249ef8df759ed2f5449ed140a09e99574a9e87e4d29e6f30de9e67d6bd9dfb40999dcf7e389dc05f929dbf71b69da4ed3a9d678c5a9d2213b59d2190a19cf8a8709cd5fbe69ccba77d9c6105649c4918f69c0635639c0123139bcf299f9bb84b249b9d0d329b8b24d49b7222de9b6a0a8f9b2dce579b2b8dff9b03d58e9ae8c2cb9ac293649a67f3379a66c7f69a4707359a38fa2c9a0834fc
  | 7, 22 => 0xa94b83e0a938f95da929c3cca917ebcda8ea807ea8d1e450a8bd2881a88c9683a8614cc7a82101fba7df1306a7cbc5c4a7ca4bdba7ba6418a7a89095a79c234da78974f5a7778458a76199bca72b3a68a6e55fc2a6df4c86a6dd7615a6d679d8a66aaf8fa6508c22a64f1ab6a64e913ca64d3e4aa63eab4ba62bfff7a628d244a5f87e3ba5f06ac6a5ef21d7a5ae4bb6a5a8855ea5a1a9e0a59432e8a57de989a4fb3269a4c976f7a4a7fa32a49c6728a47a18fda4688745a421ffcca418adc4a3d38329a3a12717a39ac362a35de210a321c3f2a320cff4a30f43b0a3091510a2abc5dda2822014a26df006a268ec84a22bdc49a22151bea1f3c0eba1e53f60
  | 7, 23 => 0xb158ad0fb1457340b13fcd78b11cca9ab0c74a2eb0c54efab0bd8805b0b2caa6b05c3f04b05a3c8bb045f50ab03e1077b00c975caff514e9afcbe12caf78aea8af0aef8caeb1faadaea9f176ae95b96fae8e3c58ae8c1e47ae6d047bae43e66cae3cc638add89541adcd7a96adb1d04aad74bff1ad404c73ad1aed5fad1760b6ad0fcf00acf4fbe3acca4161acb391a9ac9ce1c1ac8f26bdac878988ac6db3ccac4b3e6bac2c6b59ac207a85ac0a0701abdbea2eabd3209daba0d6f6ab2d826fab290b2bab0f91c2aafbbee0aadbb937aa932a85aa820f7faa79709faa6baa8baa6a444daa4f8b80aa334d52a9a28599a99157aaa98c360fa97755a4a95b1df9
  | 7, 24 => 0xb8efdba2b8d3c4d2b8c03314b8a25620b8750d6ab8195df1b8111a27b7d57de9b7bc51e7b7a44205b749d50ab73f38ddb735bfc4b72f4b60b72a0472b6bcea04b6b24b4fb6a0caf9b69f7dcbb69c40f7b67d0aadb62e92acb619a837b5f4ab45b5df9bc7b59cf503b5902909b58eadddb58b1f69b57051dfb554a760b5210755b502f90ab4fb1d24b4f54da3b4ee3fbcb4ae3bd5b486edbeb426fbacb41d317db41d2187b4163f3cb413c523b403b48eb3f7a618b3d27f62b3c24a54b3ba7083b36ec811b33c0441b2caf481b2c57d1bb274a0a9b25bf2acb259a973b2428a51b23c3b1ab2300d57b22e5d43b21f8971b193fd03b18e64c6b18017d5b16daea2
  | 7, 25 => 0xc2c1bb5bc26ca218c22c6abac1ce592cc1c991a5c1afd6cdc160a78dc149b493c11a504dc0ac00f5c0aa5d7fc0a94172bfebd318bfccba17bf8345d9bf6dea7dbedbb027becb0aa5becb0a92bec8c63dbeb27d62bea58f36be8696e4be54e56bbe4929dbbe3c4fb4be3097a2bde508e2bdb68d3fbd8cffe8bd61e0a2bd5bcd54bd569d44bd189bfabd0264adbcf03cf9bcd904bbbcb1f768bc7607b4bc595af1bc5800b1bbecc5edbbd67396bbbb2494bbb9d3d2bb67af18bb5f66ffbb5de96dbb067030baf9183dbade97aebac6a9feba6ddb7aba6248dbba47a138ba28817cba035b89b9fc80ceb9713336b970d61fb949ebd2b944d23eb8fa157bb8f976c1
  | 7, 26 => 0xcb5387c3cb5012d4cb3330fcca9154bdca5242a8ca2f0502c9f8ee7ac9aa1f49c9a6a7bcc96779f6c953efecc946bdd2c8f6618fc8e2cba9c8c8ea72c8c1c799c8903a95c8833829c85246a6c82a76fac8144c74c8140115c7d0da35c7c57366c7b9162ac7a9a766c7a83fb5c795d682c77865aec771ae64c759b303c74d25c8c73fbf98c73f73a1c71fc81ac709b503c707c833c6fe3e7cc6dcbd39c6d9a3e1c6c6f96cc678f19dc66f499fc65449bac650d4cbc5fbbdbfc5d82793c5aba6b7c57aca5cc54585aac52a667fc4f3c18dc4782d84c4775350c46bd8f1c46a85ffc4194e91c4029817c3e38da0c3aa8f0bc39ce7d1c35cbd48c353089dc2da0628
  | 7, 27 => 0xd6827ea1d65e3116d5ffc781d5eb2864d5e8ce0ad5cf0959d5b41e40d5910eafd54299aed52c7513d5220327d4f0f799d4e6b7f9d4e1019dd4aee5e5d44f7132d43777d7d369ab1bd3512ba2d31864d9d2e347b4d2b65212d2a899a4d232fad2d227a095d21a4e96d214edcdd1b1b30ed1a373acd148d45ad11a2608d0995674d07fa50ed008a737cfd91d2ecfb38420cf9403e9cf6ae6fbcf635938cf53a652cede2a67ced475b9ced1b316ced0125bce555396ce4ad0efce2cfe8ece0b8329ce0223a2cdfbffc3cde84fdfcdc36e6ecdc149a4cd43454dcd2cc906ccf8af74ccf6db31cce6e03eccc52a17ccb27505cc67d89bcc2a050dcc09ac2ecb9fc35f
  | 7, 28 => 0xe26d9beee24f976be233c6a7e1e676a4e1df1b87e1d7b8bde1cb3f90e16bb0c1e1660bdfe0df0310e048c1a6e0413963dfb60fc2df38302cdf35f6a6df017755def54073deb8a899de90aec2de56b09cde32e723de0908dcdda08d8edd7d567fdd6e5de5dcf8f7dcdced4dafdcc2d6ebdc46d9ccdc20a30fdbff3d4adbea5838dbe45700dba270bddb7c6105db7273fddb158dcddacbece6daaaa38edaa41c26da150cbbda067d68d9f6026ad98f083bd982c8fbd9827116d95b6233d8d69c0bd8ca65f1d8ad4b38d87f7bb1d85bd01cd8411c9ad82762e5d80bf947d808765ed7e5e446d7d5d77dd7ae3c91d76bb5dbd719f753d6e2b88bd688a68bd68658c5
  | 7, 29 => 0xedfd30f9edb632ceedac0ba6ed5cd378ed105b43ece2987aecdc901decd8f786ec7745f0ec65e546ec61014eec309f4aec15bfe8eba52384eb66ddf3eacca4d1eab44034ea9f9574ea8b3a97ea662230ea5d0618ea3d9d77ea2f5d06ea159ccce9c71409e9840b59e9015439e8ff5b5ce8ef8197e86c74a3e85b22b2e82245d2e8111d3ae7d9daeee7d2798de78ddb80e77acea7e761dc12e7590b5ae7316141e70bc3dbe694d16fe5a0576be5893352e5847a5ee5814ad9e5728106e54da510e53e5f6ee52648e8e4c5ecd0e4b42bf5e3b7e6a2e3b003afe3af3956e33f4fa2e3334baae3247725e2f3ec45e2da9ce5e2d32023e2a3a791e2a1c005e290007b
  | 7, 30 => 0xf8e3eb8df8dbc959f873dc62f854d9e6f82530ccf808d677f7eb5389f7bd732ff732150ef721c153f6f0fbb0f6be7f2ff6bd73c7f6a63b89f62f3c0af61f9c84f61649e1f60e6587f5cb8446f58af53bf5373f08f4e61d0ef4b2c32cf4ae6edbf49e69cff46969daf4589332f451b6f8f4211c37f4139cb1f3f22023f3d10cfff39b7ee3f36d6c95f367d1f7f36596dbf30f2ac3f2d02965f27e1026f27398bcf26f01acf24e026ef220ce69f1a7363df195bf85f153a027f1411580f1170bd8f0d81ed1f0c29b51efae69a2ef9a2a3cef37a9a1ef2e9b0fef2a263aef26b162ef21de2eef1b4214ef0a1859eea664a1eea09446ee985603ee348812ee343295
  | 7, 31 => 0xfffc633cff926020ff6a154fff671664ff65b8ccff123350ff0402b5fe82066dfe770e46fe686aabfdfaa16dfdb3f8dffd895c44fd533e5bfd530bbbfd512b57fd40ab21fd29f416fce1e519fcbec070fcbcf94ffc97140dfc8a730cfc615586fc502ed8fbc1bc8dfbbcb1d0fba972b9fba57992fb810b30fb77b89bfb6b568bfb34fe8ffb2e4632fb2524cafaf26e6dfad97dd2fad3ffe0facd902cfa7c493bfa609a58fa554296fa42def3fa11d0d1f9ca1920f98630cef96aac0af9552142f9091736f9072933f9010f99f8e3fea0
  | 8, 0 => 0x15dadce1159b56a6155b070714f312d414c25be7144456111439cce4141f8fdd13b478a2133606d912fd05a512c7ac7e12a036a6128177ed12766fe6126f593f11f546a611c9fc59116093e1111d5c611106cdc710dfc44d10bcd6ce10af5719108a8de80f970d4b0f1c517e0ed133ec0e62c7b30e532e160de1f81f0cda57470cd4669f0c9500f20c041eab0b8daa5b0b203b970aeb16150a5133e109d69a71097037230954eda1092808eb08bba70d08719fb8082f241e07f0d02407e6419707cb403407a3890607852a5a07540f080733838c05c078cc04be9b5d0499b2c10451cc9a0426a54103e572760346c6ec0327c54501c0cf2f00f26ece002f4827
  | 8, 1 => 0x2ff00c9c2f1583e82ee1b4002ea7d59d2d7c3bfb2d6782ad2c4d451b2c33b3742c1c5b082aa950482aa4095a2a3604122a339e2929ac8396296eb02d292c0d97286844a427a4a97826b609292547379b250869ae24c639ab24c4815c248349f2244d7067241a19e7240e55d522f2b390220a9a9b2205790021f40ce021d460ea214b274120bd10b4204508b51feab86f1e21c84f1da3c2791d42c60e1c91f0b51c8d2d2f1c7f660e1c1160c61c02e4e51b9b06e31b54b30e1b22957d1a44266019edd2a919e4b47719b15e6819728323196926bf18ed5c0818097fbf1803566017c2485d17c028151773f9151742223f17416487172371541703b38d169ad4dc
  | 8, 2 => 0x5046c4424f4e6d214f1c75a54f01e97c4e8f92b54d090d234cae6cf64c8d80f44c50a0f34ae5bac34a1cb69d4a0c99e049e5240849dfd619490b139748a30f48482cc71147aec13b4749554c470ecdb246e757da46ce9687465f78f8452bb7f64488eff6440fed9241cd32dd417604ab414c6349411da5b740f62fdf408d44063ff1a89f3fd242ec3f643da43ecd8cab3eca17bc3e0800243da3a9703da141243d9cd9ed3d41059b3cc117773c5cd0913bcc4b8e3b8e05fd3aa5adab380b1a5e37fc88ca375c328c36a016f735db2393352b3a5933740dd132db8bcc327c9e7a3255b50f31c32ec3315f0dca3116eaad30a331313092a0e2300d39e92ff1212a
  | 8, 3 => 0x70821968700149d46f36b6b86f321f156f1f7e7a6e04382c6d97aec66cb455396c8cdfa26bf5ec266bf2d3266bd02c766af4746f6a866f276a20792e69904ec9697c3983690b0d3968f8c50e67a3692b679e3ab8679b211f67360e8c664b1a3364bb1a68644d15206438425e63e020e462df652162a89ff76285b169620d6f8d619f6a4561356e34608a602b604bbc7e6013f4555faaa4325e471a635e199a5c5dfdbd4f5db7a25f5b53dfd65ad310425a5fb9955a44828158871ddb5731eb8a56cff38d5619d07f55e7a0d655b00d5b54bb116253ebb6ee53c2c68e538ed0be5310cae852c6dafb52b23514526f455b51529dc450ba5f8b5072fcc4506e3a1a
  | 8, 4 => 0x9790a9e097181da9967edfc895f962649542aab194ea21509492ddb293ffe5d593d86ffd9244de8392427637923c7675913e368f90dec3a28f9730f68f0252678ea1b5b78e3118c78d4f66ca8ca877188c9dbddd8c53b6888b3625d88b1d15ca8911bc2488c8f860878389bf8695eaf1868acfaf8646d6de861b4d8585e77d9d85db428985b3ccb184fccbd1841693fa83490ab0824f20f681d2870381a9d2f78130b34b801c3ae37fbb0c1d7f087fb57dcefbd27d57e2b57c1b05047bdc910e7b84bff87b4367897a98c0657a7938dc7a5ac6337a51c30476e1ad9c7673e45e7663a7c675a337077599825c74e1c74f72f58c2c71e3fb2170e422b070cd10a3
  | 8, 5 => 0xbfd6d0e9bf942fc8bd4e9e51bd16417ebb67486eba53eca2ba2b822db9c192a0b940c30cb6e02c80b6b375dab535655eb51da5ecb41a71fab35ff266b275c1e6b1d8d9dfb158ad0fb14a7c74b141b29ab1295a81aff87daeae739e3fae6ff2a8ae08364cadb8d1c0ada97aa9ad1f9a1cac8958b2ac584a90abd3209dab8e1314ab7128a0aabb0592aa70fe3da96bd003a9536d8da92e1f67a906a98fa888922ba811fe05a549f6c7a51431d7a4c9dd97a3dc3944a304b735a203df1fa1f4e361a1eb8460a185d9499f2309dc9ee8568d9df24a1a9deb9d439bea8a5f9bca85189ba44aeb9b4c7f429b237b5799f9d8c3991cda3d989ed46797a2ad8897941ecf
  | 8, 6 => 0xf6b22f67f4643038f303c3f4f2894adcf20549faf198da04efb5a3deee9b0dd6ec58a0dbe9877a69e8a9e5dbe76e1fb8e72b167be7125d9fe5685c65e4883c60e4386609e3e0a6aee3cc9162e1df1b87e0b0bd65e07b3ab3df5c7d15df35f6a6de9c7c68de2570bcddb2f137dc5b1b28dab6ff36da1ba67fd99ad6ebd992242bd916e5cfd87e9d01d7c1c93cd5b7c12dd58f793dd3ba0645d35f5289d358ca24d2c7c583d0ab1f49cf54f589cee4c42bce601480cd79adfbcb5387c3cacb121ccab0ad57c9ad816cc90dcec6c8f91191c88323f1c7fd48dcc753aa54c6579413c5af49adc58557c3c5742e9cc4cca2acc2d474bfc2157f87c026c9e4c02126d4
  | 8, 7 => 0xfe09dc14fd533e5bfbcfa734f8350b36f7fa7a3ef78cfa2e
  | 9, 0 => 0xee12c54dc708d5a6c02871debc1d1430b40748eeb03b1c5fa0e187959437159c8ff96af677cbd18269904ec95d017f51575aab964e31041e46d9577144efaef63ef2c930358f846f242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x348a90a612000014131480798c0a1201201f15090180e4036aa120100c806000000000002b2a8498803201c241a1500e4036a8348480c806000000031441c004c824629808000000081106000000b18a40200254c5048c040000000000000000031402201848302a01c8065c0381642500cb8ca21207201b759442406403848802a01c806000000000000bb0848a807201c24021500e403002828a18a6020031514028c04000018a051008000032505208000000010a20bd84140a039024000000064882424c41500e403
  | 1 => 0xec81c0b212807091001610500e82c229a84a0180000000c9108c2b08a0a128060042416130c0c000029062900809944240e403eca12600048060003816414c243aca21207201e705542402403000000018a21600424d4018c0c000000000007765090080e403aeb18a0a1280600000c542080702c229a84a01800000000000d00000829924114c6114d42500c000000000003101944140a4090c8300b212806154241403900e120100c072018010900806303000b08480c6074d6314142500c006a90240184e74c1424c0403
  | 2 => 0xf32a84980807d94241403900fb26002c60a0600806059094030001c0b212606000010131482f2ac621260201f5581424c4403002122a01c6060051454424c0fb0848aa07201800000000000faeb00a6a12807cc6150901900c006aa1203181f65093000e40300000a498a403d46050903900c000018a80905d341a53109403ae9800b2128060042414018c0c008489801181f51854240e403000008498a402066510903900f0ac2212012018014c05909303000008a18a4038d6310901900faac621260201c25941040e403
  | 3 => 0xeab0a8498a8060063109038c0c00000246290087818059094030000062a124020665105039030aaca20a072061058142440403a68040b2128060001816424c0c0c0702c84a01d301a53509403e628a0b2128065d0694142500f88c0a9a84a01d358c5150940360a126000c807c46550930100c000502c82984d7441059094036c8040b20a8198d6114142500dba0d28a84a0180115324c83090101c0b21280600000c5048804000000000008615844240e4030032a849806060000806038c24008ca8864984f55090080e403
  | 4 => 0xeca122081c8060000816424c0f802c82c84a018010910006303002120101c606004540a038c24002c21226181d74c10590940300034a2a126060045481200c24baca21207201f64c4058c540ce229a0b212806dd6010903900f826c82c82a0676509310024030030884804607cc5154442500d826002c84a01f650905006403002120301c60659424d400900d82c6a1260201b11944140e40c000342a01c607c03641642500f1ac6212012018001a42406303000300b212607d8204162010243aca21203201f644005841409
  | 5 => 0xa6b08a0a12807093100203900f8aa0a8084a018010935406303000800b2126060046494018c24008c8a805184c24550080e40300328849806060000000000014000d28284981b741a50509403002120700c607956050930100c00828aa051848001a351093030e81c0b2128060065109038c0c00c22828498180109134403030000c0b2126120000095048807b2848a8072018798c51509403ae00c0b212807cd4240203900c000022805100f058c424c0403a281c0b212807093001630500e880d28a84a01800021500e303
  | 6 => 0xae81c0b2128060016109008c0c00848aa07181d058053509403002900b20a6139d1050910100f2aca21207201b741a454c540cec2120301c80600620c1300c240001014071848010915002303629880b2128060006915320c24008c92807184d04060590940362b1a849888060046494008c24000010262900801883140e309001b08480c607cc6054542500f02c021203201f60c1058c0403e6b028481c807d91001610500e8aa0a8884a01d700e05909403e22820b212807c46350903900c004202c8298480000054c5201
  | 7 => 0x2c8b00b21280600424c0038c0f828480c07201b0509058c0403ec9800b1828060063105038c24000d21207181d3541531094032e81c0b2128061d6510900900c00a2a9884981801801540e309013288281c819d9424d400900f88c0a1207201f558d424414030f308a6a12807c54240201900c00ca21203184801843240e3090001c0b212613091601503900c008488007181d74d8059094036c9880b20a819cc6150900900c00ca98803181800812000e309ec2120a81c806006114d424c0f9aa0a8084a01f518142406403
  | 8 => 0xa0a9aa02128060063109008c0d82caa126020180109134c43030029aa6212606d910016415030008c82807184e358c505094030010a4201c6120046544304c24000102c829848798c50509403c0b008481c807c15154442500c008489803181f650930006403003028498060600424c4018c0c00c218207184f1595424c04036eb288481c8060016015028c2400ca20a05184f318142406403e2282a0212807090081631500caa848a807201800c41500e303000348a908613d46350901900f0ac628284a018001a53509303
  | 9 => 0xa081c0b212806c16150930100c006282c849818018d4240e303eca126a00c8060035402018c0eba2002c84a01e1584535094030030284880607450081642500f18c228284a0187984505094030018a849886060036141424c0c822002c84a018010913040303e0b0a84804806416350910100c00ac21220181801150080e309002120501c6120045406038c27b08482c60201f158d42406403001800a01c612000694c424c0f1ac628a84a01f319542441403e632a848808060031016424c0c006a02c84981f650915002403
  | 10 => 0x2322a0046139c3150931100f88c0a12012018018c4240e309002122a182607d9424d410500f3a62a12622018001a454403090021220880607455354442500fa8848a807201f3185505094030aa120101c8060030016304c2404ca21203201f65091000e4030332882814813956350930100f8a8480407201e5594424024030029aa2212606c14649530100cba0d29a84a01905091000e403e62820b212807c15354c42500f382aa1207201f058d42402403e231a848048060063145424c0c002c21220181c25950080e403
  | 11 => 0x346a900613d56050930500f9ac2a1207201955090080e403003106081c613cd4240603900e820d28084a01901944140e40cec1820b180819cc5054042500fb22002c20a0657458059094036aa126a004807d56310931100faac2a12602018000000000001000342a212607d56050910500c002c29a84981f6109058c5403aeb18a2a12806c5424c400900fb26202c62a018005850509303e0a120100c806000011531480400c628284981d74c5059094030f1800b2128060010440038c240000000828845340605909403
  | 12 => 0xeca120b1828075d3101642500c00a202c84981801093100e303001900b192613093101631500e820102c84a018010931002303001b084804607c46354142500e82c628a84a0180000404c5201a0a8aa02128060060095038c24002002c8298480058424c53032aa122a0048079c0550903900c000301407184878d805909403000802a01c6060000816424c24002aa12071818001a454c4309ec9800b212806000000000002e800d28284a01800c4058c5309000b0849886060013016424c0faac6a12202018014153109303
  | 13 => 0xb24a0046120015016424c0f02c628a84a01b1581424c4403001b00b212607956150930100c006c28a84981f354551109403003188480c607d94254031500e8ac628284a01b100e05909403eca126201c8060061109038c0c000c0a807181f6109154024030020a0301c612d93601642500f8284804072018081a5310940300212628046060065109018c0f2ac621262201d340e05909403e2b1884988807d94244000900c000d22a40184b11944240e40360b02849808060063509310c0c008482c629818018d424c0303
  | 14 => 0x849804060030509300c0c008c9000318480000424c5203002120b0826060036416414c3000000a807101800c1300063030020a4a00c6120042414038c0c0000000628808009905905309002126a0826074d5154c42500c002c21207181878c505909403eca126080c807c46550930500f8aa6a9884a01f65093140240300282a22126075d0081642500c000d288849818000000000009ae8300b212807cd4240201900c00000046290080158424c0303a280c0b2128060046454038c24008482c62181f158142406403
  | 15 => 0x6001c412000000000002000c2a12031818000000000011003288680c61800264c0008c0c00828800718600145059093030032a848806060050016424c0c000008220101800020180e30c00000848984060041414018c3000208800518480109304063030032a8498260600424d4008c0c000000004883000150080e3030000000000008002550d300c300062a122018180194424c1303000aa828046120060545424c0c00c2a9884981801814240e30300212200046060043402038c300000102401048000035406203
  | 16 => 0xa21824120050540424c0c00c2a1a03186000004240e2030028aa22126060036544424c0c00a2a8884984800000080a20900232420046120000806038c0c000012801104800000000000700000849884060065509038c0c008c98001186001854240e3030020a2001461200464d4104c30006202c82986000002000e209001828480460600000d4028824006aa12011818000051509203001800b2126060020515200c2400c028a8498180000150c1203000002a0144120065109104c0c00c6a12031818008105880309
  | 17 => 0x282849886060035509100c0c00ca20a07186001091040e303000aa2a0046180050540424c240000000090808014c0590530c000aa828146120042416300c0c0082804031860000000002101002326000c6060061509100c240020a1203181800000080e2030018a869886180006416424c0c00c2a1a6218600000454c42090021260980606000014442480c000018a40100800d920002309000b00b212606000000000004800c2a9a84981801090540e303000000001420200264c0038c0c000000c07104800002500e209
  | 18 => 0x310a0a0a6120053541424c0c000002c849018009525002309000008a81c4120015402038c0c0020880071818014d5310530c000820b2126060016416424c0c00000008488080195424c530300282a020a6180063509104c0c00c0a120318180099454c0303000002600c40600464c0038c30006aa2a401848014d05909303002324a9806060042416304c0c0040a1240184800000080e2090010a420046120016540424c0c000029884901801804240e303000000301c4060016416424c24000d12a601860004142440303
  | 19 => 0x232629886180063105100c30000d22a60186000001540e2030002a0a01c6180030016304c30006aa124018480194424c53030002a8481c6060000109028824008298807186001191500230c00302a6a1260600464d4008c30008c8a80718600000424c12030030284804606000010901880c00000a884901800593500230c00000629884060041406038c30000d28084981801051540e30c002126081c6060031016314c30008680c071860001a454c03030018a8480c6060046440008c30006082c601818000042440203
  | 20 => 0x232a018a6180061509300c0c00c02120118180000058c9209000000100c406000000e01880c00caa122098180195424023030028aa02126060016015038c30000029a84901801193140230c000348a98861800000c400880c000018a40900800004140220900300a6a126060035509104c0c006a9a8011818001a454c530c000006a212406000000a03882400ca2120118180055424c0303003108288061200424c0008c0c006298801181800000010110b000040b20a6180053545424c0c002c02a0718180109500c5303
  | 21 => 0x302a221260600000c403882400c6a0a07186001093000630300318849806060065509310c0c00c021203181800c1254c030c00302849826060063109310c0c008c98807186000002100e20900000000000260050416424c0c0060a0a60186000414344030c0001c0b20a6180000806028c2400c2a120118180195414c030c0000000000006000694c414c30002002c20986000993000630c0032a86880618000009530083000c0a9884981801193500630c000002081c41200000d5200824006c82c84981800003100e203
  | 22 => 0x4281c4120036540424c0c0086804031860018d51509303000008a880412000001631080c006202c62981801093140e30300000002102020063541424c0c000020a07104801051540230c00000a41824120015454038c30000002c62904801053500630c000000a01c4120001816434c30002a8a801181800c1059093030020a0101c61800304c0018c30008280c051848018550509303000006a00c4120063105018c30000028062900801051000230c002122a80460600000c500880c002a8a8071818018d424c5303
  | 23 => 0xb20a4120030416300c300000190071048001a4544030c0030a868806180010440038c30002aa0a01186000c1254c0303000000a00c4060000105018824000009801101801193000630c000040b21a618000010910480c00ca08207181801191000e30c001326001c6180010016104c0c002002c829860009930006303000000b0984060063105008c3000001a803101800000500a2090002a0a01c6060015509008c0c0020a120118180185424413030031a84804606000000602882400001a820901801053100230c
  | 24 => 0x2a0044060000109038824000002803104800c40080e30300000400144120000115210824000009a2010180000250062090031a848806060061509314c0c000002c609048018c5050530c001aa6a004618000014831482400000800310180000254c02030031a84982606003050d300c300062988011860000015002209000b20b21a6180045495300c0c00a0a8086986000554140e30c00000a21924120000016424824000021201104801455110d30c00232620046180065402028c24004aa0a60186000c1454c030c
  | 25 => 0x42004412000010501883000c2a126098180181424c53030032a0101c6060025515300c300000098201018000045480209000002a01c4120042406028c24004c980011860014d5010930300000269884060000109018824004202c429848014550509303000008a99041200000c401880c000020a051048000035002209000040b18a6060060509310c0c000008007104800003000e20300302848826060030016304c0c000010207104800001000e203000000100c4120020016204c2400849aa011818005935002303
  | 26 => 0xa6a0a418000010921482400002908290480000454c0203000008a988418000000003840c000021240104800003144020c00000828044180000105100824000002c86906000004140e20c000008290841200000c5008830000021220904800000080e20c0000060980418000001630483000000800110600000454c020c000008680c418000010900880c0000182601018000031440203000002a804406000014c41483000000aa071060000021484209000008680441800000164148300000102011048000050509203
  | 27 => 0xa00c41800000c5310830000021a2010600000000c0103000002a8044120000140424824000018807106000000540e20300000208044060000081018824000020a20106000005050d20c000000000c206000000013040c000002c209048000000080109000002080c41800000c103880c000028a84904800003500620c000006081c41800000c101880c00001800110600000000c010c00000608044180000105300830000028a8690600000414c420c00000a0a1241200000d400880c000022a629060000045485209
  | 28 => 0x2a00441800000410088240000182011018000005880209000006000c40600000c5018830000002a0510480000434c520c000008681c41800000d410483000001aa011060000031406203000000a81c418000014042480c000028886906000001044020900000849084120000105304830000008207101800001000a209000000100c4180000080018824000021a6090600000504c420c000006a8804180000140414824000000c0710600000000c4103000006a8824060000140414830000008007106000003000620c
  | 29 => 0x62004418000001621482400000aa6010600000434c020c000004081441200001151008300000280629060000051109209000008290a412000001630480c000020a20906000005050520c000000b180418000005403883000001aa20906000001540a209000000b1024120000014038830000000005084800003140e20300000a0908412000001403880c00001aa01101800002140a209000002081c418000004000880c00000002008180000058c520c000002088041800000c00388300000000000060000005841203
  | 30 => 0x1c212000004000882400000820510480000504c4203000002a98040600000d510080c00002806290180000154802090000000004212000000030440c000021a20906000000584120c000000b180406000004101880c000012a20104800002140220900000208044180000141414824000021a62106000003040620c000006000440600000d4008830000020a6290600000058c5203000000018a2060000055008830000028086906000002100a20900000829004120000085100824000018a071060000041481209
  | 31 => 0x1091090000000212206000000031443000000008288600000000401090000000108212000000041442400000002088480000000851090000000102212000000010043000000000308600000000c110c000000021a21800000003104300000000010860000000002103000000001c2180000000104430000000020881800000000610900000848804120000095008824000012a209048000025041209
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x38130481104403038030400f0040e0280d0300b0040a0240800c0700c0600c0500c0400c0200400
  | 4, 1 => 0x1807050060200e0001a050160580606408034160441404801048060580801c1805c160501205414
  | 4, 2 => 0x1b00412
  | 5, 0 => 0x44130c02f0442e0b02d00c050b0010ac2a0a4110a027098250042408c1d088210801f0781d07003
  | 5, 1 => 0x1042c04406058400fc01004240f83d0f03b068030503a0043900c030e00100c370d8350d0330c831
  | 5, 2 => 0x144240ac5000c1313c4e0c44d1304b1282c1244800c471181a050450c444040030044304c420500a
  | 5, 3 => 0xd45f1785d1705b04c310b00315c5a0e4141643116057158160cc55150530e40304c52014480144e
  | 5, 4 => 0x1bc111b8031b41e1b01a1ac3c0b06a00c10050691a0050441a0046700c03198651901118c6218460
  | 5, 5 => 0x40131447b1e87900c1000c7800c141dc0a1d8241d4720280100c741cc0300c0300c720f0711c03c
  | 5, 6 => 0x2248821c102181321414204100408420c130501e05003208052043111c50004801fc2e1f8031f47c
  | 5, 7 => 0xf097258950c80a250220e49315c9205027094910ac9023c221984823837234280f08c0cc8b22803
  | 5, 8 => 0x26c0327c431440125c3100c7b0b09e00c032749c00c0315c3926c350503316c9a0e4992043526003
  | 5, 9 => 0x2a4672a01429c2c050110f011298a50b01400c5929043058a30f041098a205065050a10403c00ca0
  | 5, 10 => 0x2d0b30488e00cb210caa050112c4b02bcae028ad2b0530683c0e4ab00c03044100c0052303200caa
  | 5, 11 => 0x28c1014033005a2fcbe050030400100cbd0cc652f06e0c4bb2e85f2e4b8010b7170b626c052d401
  | 5, 12 => 0x3381410c03334cc120cb2b8ca0407305054324c81ec31044750ac7b068c70c4c60482c314c430cc2
  | 5, 13 => 0x218db0c4da3643c13003360030b01a35c1300c033585b354d426cd3280d23441e3401033c3300c4a
  | 5, 14 => 0xb003004e824c2539ce639416390130e4e338839384e037c8d0442c378032280a3747b1a4dc07816
  | 5, 15 => 0x3d4f400411050f30b0f23c49d00c393c0353bc110bc393b87b3b4ec0c4eb3a8e913c7b22c030c447
  | 5, 16 => 0x28fb00c033641400c143e8a4050f91ec533e08a098a23dc0320447068562840104403004101ecf6
  | 5, 17 => 0x45032d01a045020505a044034050000411388ff3f8d500c0300c5f0580100cfd19cfc2384f07829
  | 5, 18 => 0x324a84390d30d0c0d45b278c30150b3082c15c0342803051094210700cb44190500c1e04c3900d04
  | 5, 19 => 0x451600c0134c3300d15239142041104c140411300d120b81a1201a13911324a0015103ad0f11c03
  | 5, 20 => 0x4811f4785700c69194dc00c31050d900d1d4711b00c0300d1a294650b0110443904c3c4651845c01
  | 5, 21 => 0x10c111981a3a80304033494034912333922014144841100d1b044010ac3c0dc0301814370a505003
  | 5, 22 => 0x4b4030409e2292c4ac14204011d92a198f10440300c5440929018113c484194114a0030f12735126
  | 5, 23 => 0x398031ecf919134050144cd32050034c4544c08e050054bc114b91a050111987b1d011408112a86b
  | 5, 24 => 0x1950721442414010401a04c0400cb54e84d0c5391584e00cf21e403094034e1374d8ff1508105135
  | 5, 25 => 0x2a0135013f2f0010f031230110fc3929c030413e4f42c091080893c2213b045070446e4101442113
  | 5, 26 => 0xe40300d452e803044a8239140a85c029441383d1ec0350c1e0ac03508461483c4414100cb325011
  | 5, 27 => 0xc0100cfc5340300c140f0033647b531220503552d4a1783c06803524035204751c664514608803
  | 5, 28 => 0xcb6550110ac2b54c11068110512404c0313c390a9522f01605951050e00111b540570e54f1bd4e
  | 5, 29 => 0xc2c050350500100d5c068140040500d5b56811044115641435d2900c43561571d5565551b05013
  | 5, 30 => 0x14050f00358d624d4e605039585315802557c031943c00c390b0314dc1e13039578030e15d50853
  | 5, 31 => 0x4414218d85ac9b44c9a108035a8355a56859c2c0516610c950f0140440115c3959411151644d414
  | 5, 32 => 0x181720457100c3c5c00a0500140093068011996f00d6e15c015b4130296c00c0e44c144401014003
  | 5, 33 => 0x294543cc110a9775288b15c0c5d8132781e5d43950c671d8111f46400c8b10d74595730f01600c4d
  | 5, 34 => 0x4454c0697c1d4040f0760457b51d49520315e8115e47b0141110d7851c03050111ec3c2bc0a05111
  | 5, 35 => 0x449a22c1413d8010d7f5f857044140a87b044070e4c404c0300c3c00d7d3083c3f0310f07b26c11
  | 5, 36 => 0x61584051832d82b6081600c10308310442c0500304c48604311944805011274140448104c7616d33
  | 5, 37 => 0x22d8c62c140b0116280362403040120041162001575870458613013578115743521011381240e4a0
  | 5, 38 => 0x14005218f100cdc0f039115695a81113542644313343c3a8036408b63c03004666385d068d163431
  | 5, 39 => 0x503c00c035cd89004035c9940044348c840141a0508b148010787d64d9210d020ac145981e2b803
  | 5, 40 => 0x1519a13c1600c242cd76195993002f46c3113c475d8130447a0f0390699865c640e4396599511c13
  | 5, 41 => 0x325a300c1a6890963447685a067c1e10d1a050030697900c750c59e04405675794ec130e59c66c11
  | 5, 42 => 0x198762cc8169c03041a604c5769403014142743c16c1a18c1426c110f40520d1b690030450016cc0
  | 5, 43 => 0xc540e5ac544e0198e06ad4c0e5050403500d850b0133805100c05231aa015856a43900c160c5a8
  | 5, 44 => 0x44036c90200c506c4116c014058f70f01100daf3e405051ae0281000da9040116b454050030c987
  | 5, 45 => 0xc100cc816e1b70501d0f1b60502b0692915c1413d7046431051b5068111edb40458f00c016cc13
  | 5, 46 => 0x14cd0507b00d6d6ec05005230c4396e831660330b0140cc3304db94403116c0100c1100c7b0f011
  | 5, 47 => 0x380764a8030b82c1511d014030bd110d4110b0540043e00c4f00c1415c05145113e4030dc1300c33
  | 5, 48 => 0x50751cc0344c4e70003018336fd11078032f014004116f908138141140411d9a6f4030502f095bc
  | 5, 49 => 0x7211171c050304d04cb617014058037181a7151000c1171059051c339c3904454708337045204c11
  | 5, 50 => 0x6689e0683c4b114068030c4147343c10da70f0030f0110c4140440500c047300372dca15dc905842
  | 5, 51 => 0x6b9a90b1cf0281a00caa069430cc160e41e0d902068030447473948634081c9291bc111b80516968
  | 5, 52 => 0x2042b16811524030c4040042c74c1a04401285117490204c3113dd111c3c740140a81005003264ed
  | 5, 53 => 0x3154c1e06885
  | 6, 0 => 0x755df754291d9de775d57716176dda051aa051d904dd80cc0375c01068b600dd60cdd500dd4628b6
  | 6, 1 => 0x15014045e61d9d5388290503c0f1e51ec03791e3425651d81e78803784107543326c8b499da781aa
  | 6, 2 => 0x6180a7cc764cdf27c45b4994204014051f0051ef74da17b9bb5847b7b5ec595eb489ea7a5e879cb6
  | 6, 3 => 0x51ff090b60b1fe7bdfd7f11b041fb0cd37561fa015f9091d5561867e1f77d8337541a7d5d57d1e4
  | 6, 4 => 0x2b81483a0d830037560b48a0a18c3c5943c014b60f2098217f0520781a0550a0480dab8086380600
  | 6, 5 => 0x8649b8601426e176edaa755cb8595f854b68503315213042127549e844038407b0c9910060f0508b
  | 6, 6 => 0x14148781a04c3c1ee230f21b889d58846300dda00c548821f7c5d50900a0781487a1d8721b86833
  | 6, 7 => 0x128338b0100cd1b0522b8a83938a29110296ee01091808a0b601609765e60f21c89d7089a2589014
  | 6, 8 => 0x16c13042378da1b1d93c4f235389aa8d2338c88b0a48b8c4147941404e308be2e8b454079d500c24
  | 6, 9 => 0x25c3c5863d9040a5c1092e83990033375d5670118fe3e8f63c2b8ad8edd68ea391da38899d97ac8b
  | 6, 10 => 0xe408061c91c0a919d500c16508577f9d500c2915c149161000e440f243051fe618330f08b85242
  | 6, 11 => 0x9442900c9e9403393d9c005d57563682e4e9364c92c57052433fa4a76476388ae77e490e40327a48
  | 6, 12 => 0x339611500304d339640a0cdd40ce550f21c9621a1ee5726c1a959332d8bb9501000e550ba5494e52
  | 6, 13 => 0x991aa7fa5d00c5798c010165e98a6100c2c6aa55982307542493c14508030ce5f97a5d971fe96e5a
  | 6, 14 => 0x3885b46e4378d899aa699a1d999d220a4031ec9e1fa5d050e26891b998b6052127785b2d84f02a65
  | 6, 15 => 0x15eb9c83c7c14226e2405271850ad22c039c003618149bcb602a6e1100304e6d7a45b045d59b26b
  | 6, 16 => 0x52760a5370299d9d40a7544384c1a769fd0461452cb68d0b54dc1e0500322c63046740527302922
  | 6, 17 => 0x3a4030f0039b80386165051420c801388b600c149e2102d89e625fe05165915fc092770f22b8151b
  | 6, 18 => 0xd426280586dd49f22e2d89b7be342a9d59ee7a0684f779ab16c102d9334f00a00e7900e140048b
  | 6, 19 => 0x90e800157f9fc107ac8304c1a375d5051d60400300e7e8f41a2b8630f1eb02a3c7564300e7d3a5d5
  | 6, 20 => 0x768838f6860f04a04dd59300a8f83c0c685a11f880591029d5756835087ba0a6e279d57f831a0433
  | 6, 21 => 0xe45050100500a0f1f300c5b671d50516126e3d86c4704c1e7547b04e892da8888dd50e6870e631
  | 6, 22 => 0x6728d9f0032b5fe9ba130ce6e7781484a261f80a7568c0163fa2e3ea2a6088cad0a6438da1500deb
  | 6, 23 => 0x9321b27a980529789076a582ca46956c8241505ba51d506a930b9b7a483ca46900501000dd5a3e8e
  | 6, 24 => 0xc85b95e1b00e9f0cd332b5d5a799da769c05054052147541e7569ba6a210cc9b84a998500a0cc10
  | 6, 25 => 0x76c4a0f1da00ea8a9c0316e86052a6a943ca92a307aa288c4fa85d51d80100c050502c0b003a8010
  | 6, 26 => 0xc9b00d0f878310504f00c05151d598e31abc1e42403abaadab003092aba25d587a3d00c0aaaaa9
  | 6, 27 => 0x7a2b575043ad20502ab30cdd5ac814014034cd3c8c2b1ac03ca864c9a522842231526e8f8320cdd5
  | 6, 28 => 0x6a9a75424050ae8d24bae4148b8030f003acab89000375403765da696b72da1388c0500eb675612
  | 6, 29 => 0x18e8a27ac01283cafc0305abe780b6af5d5af1d546c0300ebb05236675dc0408b00e399bc33aea96
  | 6, 30 => 0x755d5891d500eba22ec6b146607aba042c400dd511e397562a7cd3d00ec3b080100ec1051d55c04a
  | 6, 31 => 0xa203c0c4cd6ca6e758104dec900e40050140926c75814b20048d2c70a42900dfe00e2a4f28026eab
  | 6, 32 => 0xf0667f85b7dece944b60165500ecd0501e068b62d883b30dd0cead9745bb2ddfb2a998723c0f03c
  | 6, 33 => 0x2d814b449eb4029499d5809d50f0330f1da6852600c10754039761e7e01400dd90a41eb161cb3c0a
  | 6, 34 => 0xaadd56a9ebb4c01509d506a6016e88b49d5a4a460e5d5a88104f19c0c8541d87b0f1d59541a06a89
  | 6, 35 => 0x84a566dde07547b0ce4f754540521204c1aa38110903300de4b56d40518688ec422c299552675433
  | 6, 36 => 0xaa1d5a64010f2d6374760b014660148724f04df446c3304df2756696c814b0df711c245082976623
  | 6, 37 => 0x670546aa57051d500d61b65da756c800433ab69db6254a26162edfb0681e75424128832d965052d7
  | 6, 38 => 0x6da8783c6603384522051de88429a18a5834146fe6d93c3c781650a5d40f200a841304e402d986
  | 6, 39 => 0x92c47840031100118eb80524b3350f46e1e052a6756601521e756670f0030f014050630f00315260
  | 6, 40 => 0xcc3ca2a1c0401415dd9052ab00e4426e3db71d5051c893edbb0e230cc9e806846247ba610fa861e
  | 6, 41 => 0xb79fe04e1b0cc298d4548aab922cae0591e0522d894fe1ee2e388ae045eb0a623b758686dda22c4d
  | 6, 42 => 0x9641426c109444f2801100e6d7b900092b60141a0507b8e03c46e237568987ab902a84aeed984236
  | 6, 43 => 0x4d65150ed090169466938ae005280b7c8b1da2450810016ba00cb76ecad8506d0901a00dd54f657
  | 6, 44 => 0x26c3306a4f050140cc3c8d8010e43c04405a08148f2881d9fd5080300dd6050e904e407c2342da01
  | 6, 45 => 0x7b0039465e00d65a1298960760523da11d5af09eb9033b8d6194454952e20f07b7ac29b863d95824
  | 6, 46 => 0x50b790032a6dd41f81000c14b981f0101405014790330043300cae0f2e500d26069e3808637ac33
  | 6, 47 => 0xbaa688fc01a289e7781487986ba64538ae30514200c3c8a6650f16116dd5ba20526ee715c1422c54
  | 6, 48 => 0x9789b00e717faed7deec1345b006eb0521295998a603c0114200dbb752022da6c755de7bcb600e1b
  | 6, 49 => 0xc29bc84a77011755d57542968660804a5bc6634785446c10acaf026eef0681000d33a6c33bb9d5
  | 6, 50 => 0x1d89ebd6f4594032d803b703c0503304e318ae770511b151eb7551b8d1f0b6289bce3c9d41404d98
  | 6, 51 => 0xcdd5be6f888e23509e0a6c3100c3c22e1bb888b0ccb6595de044050f25d152847541423ef7bd803
  | 6, 52 => 0x7a46326ee691414aac14beefaa119d8803c7640a0501400dd5a667b9e85b04cb67540118cb60f07b
  | 6, 53 => 0x2a392b68390300ab96504c03bfc39a940abfafdb0c1662403779d50523d0f0ae27afc0b044ad9d6
  | 6, 54 => 0x2b61b2da34c04e200ead05011050ae76a2313eed878bb0c83c00dd50c81a9021b00c7b2d9d504013
  | 6, 55 => 0x2d9db2d9ee0c40a4006375645041d5c11d81b5de00c0343c1ec0c5400c3c00c9b87010c0adeb8dfe
  | 6, 56 => 0x2b6e62d81a46c331d83902813791d50f29b00c1a079bb2b411079aa004e218c0300f06c140326d1b
  | 6, 57 => 0x16f074261b828050ce48045ee151d50f2d70a476402807681400de095454a51f0930b60164ba4dd5
  | 6, 58 => 0x8b814c24030e634015f61525116c29a7dd5b8d420b30899c2404dbb00c472bafb22e548480a0f014
  | 6, 59 => 0xf2aa6c81aa91da26e77b9645a9dee90d657d8339770a96c8f00d429b854029f30a40a7f42904e34
  | 6, 60 => 0x75586c3429a65d9930760a43c27a1c0f30c859612dc9b8f5df0507eab04a00e3900e4004c9e00f0b
  | 6, 61 => 0x282984ecc930b50502e13e3dc400127942a3aef0140500403aca54c3cadb1c0575496c3ae98f454
  | 6, 62 => 0x7689e4cc63779e02da55afee3041980501407a984f2b575648005d5c44e922c117e1d98c2b118c01
  | 6, 63 => 0x79d338b149580346f1377a7202a3c0a6070cdd50169846c2c75712046b200c97052787fa300ccb6
  | 6, 64 => 0x143310dd500c2904ce28acad150147a033624334cd1b0cc3c0f03313c0a0f063754dd9bf15aca96
  | 6, 65 => 0x50b190445400dfe0e65d2adde350bb7571822e4aaea23aae63c5d3c0cf16751d50b0140a46323e6e
  | 6, 66 => 0x18c33152b6006440529a9b4332a814389d40a6982c4010143c595e2a966c6721305a1c1ee2e8a9ab
  | 6, 67 => 0x7af1bc04102e8339107605005052de4ccb9968135841100dd50b11b1ec398c31a7be9588de51dacb
  | 6, 68 => 0x531d045d504c8b306230689b0cecc6cb1c754147bd091500a00dfb00e0baf09b619f98507b7813d
  | 6, 69 => 0x91d5c79090285bb48148428a0505b00c1e99c0a00d3c585d526e0e00de4374030cc140a45b9dead
  | 6, 70 => 0x2b5e48d2de0f07b16cb6b982caac763f8ce779e48761cb501126c03151aa15263151d51da346a9db
  | 6, 71 => 0xc62f508240f014041fb878b6152100b25400c1a2b4dd756b91db1f878838c0140783c7c22404014
  | 6, 72 => 0xf1650b0100f011b95eec81fd04e7c0ce55051e3029d504c83a851b36e607ace90519caf0ada88b6
  | 6, 73 => 0xcb622c1005005858330f198c8c33792608888b853224cc037580a2da3d878aec84ad00e3b75414
  | 6, 74 => 0xe670e41a59454a3e8ab32892d9ee8794200c3c954030b0ed7543c3d5eb2ae27b632400e8f90d33
  | 6, 75 => 0xe51068149e1d6051ebb749e1ef210280392833afe770a45b9381406b2584d1e8923d00414028d4
  | 6, 76 => 0x4cb67a18900c29028767547622c3c87212a8a01b9f2606a48755d30f1d3978034cc0a5962701653
  | 6, 77 => 0x849e8ab80300d42778b62d8bb9281475414152620f0140ce61754140503c0f02c0149e84c14c9e1e
  | 6, 78 => 0xea12d4e20e41100dfd16c2900c14a60339a813ca6a54cc030501a6aee5b803cca0339981100c8b
  | 6, 79 => 0x424038b8970a61b388149d014b3c3c0523d2db2b2da98092720140506810ca903755b7975d50503c
  | 6, 80 => 0x52679032eb60330cc0372c66cb72c00589754030501116c5ab59700ac54aac3c4284d00ec37be98
  | 6, 81 => 0x9f44f958330f0ae686d71ec9bba9d50524f046ad00e081ee236a803050b68485b16a1c3521e6a93d
  | 6, 82 => 0xf0147f6b92d83c7dc11bc1eb20deea39d5cc32f9fcb622c1a06abf454019f8051503950a4615029
  | 6, 83 => 0x1ec54a84337545b400b6754149766f0e73207a05594322d8140f03ccc4297ac8300c1400da181c10
  | 6, 84 => 0xd652b8140a41a0f109756ba04014014b6595d6b7b2192c03aac030a42ccc24400c143a7330cebc
  | 6, 85 => 0x52390068104cb68d0147940300c030f1d52b4ce0b03c88c14594b6900130f03ca31612b4a525c24
  | 6, 86 => 0x9ddd500c549b8050064b7d803478030043ccd0634248faae8f04c54aac24050540140326df304306
  | 6, 87 => 0xcd41074c2987a1ba2c1481d33594038fe2718e51b6010052390cda00b0b6c843c46c03879d504db7
  | 6, 88 => 0x8e73895403014b6aa4038780a2de0922c3ca91e37e1d540076597379b401150038d32000dd50cf36
  | 6, 89 => 0x150fe0cc290f289878034de550f1d50a6ff00c119add50a5bb18eaf1ee1e16f3977dd56183284a21
  | 6, 90 => 0xf0148056115003826e8a443c0682ca84b5a4613c8c10a2e99ac00306833858b61503c0cc2c04c7e
  | 6, 91 => 0x9022e8c41e25c295966e050019b854756149741396c14acac1090320501400e342d6561dae30b1fe
  | 6, 92 => 0x374030cddc7544a0523404e1a0f01aaf41400c14a769b1ec9b7564004c057543c068140f01012b3a
  | 6, 93 => 0xcc572d8140064413c130445418df8b1a9a05318078d4b1299cec140cde07ac547ae4001411a74b6
  | 6, 94 => 0x8726f00c033f82c95a553888b2b811755f827814901a1754b612b3d0442c11c0504f3c508247543c
  | 6, 95 => 0x7dddf05239b3a981ec03028547fa102788b2eaad068b69cdd50047b82d1b6dee300e98b28039188b
  | 6, 96 => 0x9543397a7804c9ecb01a00c7ba1b1d2d8030466f1d81475411050330f0138691b755d586e8f4cee6
  | 6, 97 => 0x90142d87b46e6f
  | 7, 0 => 0x756abba34861af68c34787346d03450a429d10147fb44d13430a742d04b6c62ff5c340a9b3f9573e
  | 7, 1 => 0xd434fd0e138d186d39f57fa1cd35e1c1affd332dd1f4ba42130534ac16149f260c74b6d24330a429
  | 7, 2 => 0xd6ea6c8f5ad65c8d6270d5f56d54b686029d5340d3618152e9d4dfe5c344ba5fed4b32d13517d4b6
  | 7, 3 => 0xa5766c1710d94b6c1b059bb648c35cd8dd5d8b61d8170d7f5e0535dd735cd26952da2a2d970150b6
  | 7, 4 => 0xdb186dacb6d8aab9da1c75570a9b6abca7688e769c170d7769d4c03da33ece25dd9cb6755ebccb2d
  | 7, 5 => 0xdd2a2a99fe75773dcae29db42dc770d75d52db56d43425c34fdbf6e8629bd28b691643db5fe0a62a
  | 7, 6 => 0xd6b7edf5fec31e18c37cb6f7ba4029bdcb6d6df5dea13dbe607fb7900f32d5e30de3779db76dd608
  | 7, 7 => 0x8a8035c218d3f237af86e172490f5de134ce0f8288f817acb675780b8b067577fd46605c21cd19fe
  | 7, 8 => 0xd70b6d266e61b8de3170e2de1c8d70e2a15a5755e25e19af88e1f5372276d135d8d292618297f9d5
  | 7, 9 => 0x977429c21cbca23b8a905c0b6d3349757429af4ed0dfe97791c1a1cd43109f390e3f8eb85d5a5738
  | 7, 10 => 0xe5f5a8aa55e5b7ed2833dd77d9ba18c7d70c6243c8f92e567085754e532d61b935c029d5f92dcee2
  | 7, 11 => 0xa566bd4213d2af62d8b6e2f40c6b38c6986e665d0a586a577d8226ed29d5e62237fb530a6a0e1214
  | 7, 12 => 0xc75707575bdd74a90dfe8c186d8361982180a7672db9dd879ca439bd965dbca08e6a188d2700a623
  | 7, 13 => 0x5c170b6e13a9a1ce829b5c342a9a2ac6b532d9c8e7f400a630b8a7c2da5d0a660e79dfde029d0389
  | 7, 14 => 0xe7fa3e8b6ade23461b7fd16900ce55e7ea22db47e2fa198328e5dc8d8349dfaab772dbd4170e52f6
  | 7, 15 => 0xe8586773a5e92a09bb437ae6e75695a6f857fba18d1d59162ac426e00d700cf38d1029e16db9f170
  | 7, 16 => 0xaae43977abd33aa61ba9a8b92d77325c1fea4226e17459c377d8af2e43a8e42089bb61e9c29e9b85
  | 7, 17 => 0xdbb85e2f9a9bb62d51fee41708738beb7ac872f2d2e6bcc8b6e6a43d12340a79288dfea4a6ec8d86
  | 7, 18 => 0xba35f86354e7ea688fb02d9fe0a7aa0a655a89860ccb6aaf23823af84eabde3ae61b79755c8c7cb6
  | 7, 19 => 0xd2f56ed1dfd85d561bb3ec9d57fa2ac1570e127c2db3e5c39290dfed52abd9bb19ba76862abc15dc
  | 7, 20 => 0x9b970ee785da7930a41461a76e32159af89757a1b0b77ee18690f49ede76dc1df0f3b6ed4290a74c
  | 7, 21 => 0xa4b6d5346d975d82375d2970e5e5d7561ca13472da5d0a5fe9c26ebca455c2457573e88f8bd465d
  | 7, 22 => 0xe9fb361a5d772558c170618b62db6f9574fc61e1d13baa11d5d68149b829dbbacee239cb795aaf10
  | 7, 23 => 0xe4e907f9e17f9c8aae340a7a787392d8aab0f3bbd09d5b89fed574388d70c77997566000f4cd5706
  | 7, 24 => 0x88effd9ddcefba92db05e8bbdd74b6c1429d2faec934be8f9b77e55e2d865c1700a7b2ccbbcee6e9
  | 7, 25 => 0x8d014c1b5f872a69db05d4218c6c297735680cb65c3560a5fee87327d5fe05399a6cb67f97091738
  | 7, 26 => 0xea65dd58b6e8743ebbb5de170aad707af5b61aa6c69d5b6cb62d9fed936cd2b7eefe9bdc6238c372
  | 7, 27 => 0xce0b6ef305871860a7a9a883ce9ba35c3b5d61df2db65f02f6e5740b874d860299af2daac14eb342
  | 7, 28 => 0xc8e1c75403c69df619fe61b42e49dcca390f09fef04145c2ffd1b7fd9b8a02b92b6f4baaee9d76e2
  | 7, 29 => 0xb89fe721d5a6ee9754b6f133e91757e8e90f0ea60a7467f9dfba36c5c361d3c29da170e1014c8e34
  | 7, 30 => 0xd56f70a7c6d2ba1d36558c1f5f170578790756237fb4fe8e2a0a5fe75634bdf92d92abb8b06dcd70
  | 7, 31 => 0x5c21cbde23a6f40d11eb87245b6dc8dff380a403c631f8235f9b829619d5b89f588e7cd57c7acddf
  | 7, 32 => 0x2d8299bb465c26baaf7c0a4b6a5789d433890f88e1d70f2bc97ac0a954b690eab2da432d9700a7c8
  | 7, 33 => 0xe2f10618b69774ff36f2ea986e3369a6ef6c6255d43979d9d5f072df3340a54b6957cbd0f1ddef91
  | 7, 34 => 0x955d5f425ddf7cf5c2f6e1ea60a5fe2d8332da34f2b558c243d6d70df3ce5c1d5f177577f4bf1fa0
  | 7, 35 => 0xe1a34f45860522384e9bbff6161a08e6a609157061b729c3549af425c34a61829e2f6a0a6e1f22ab
  | 7, 36 => 0x85750f2586e12348a9d500d70dfa55cc9eb90f4c0a61cd03bfc6dfee76abd03ced2a03b08299769b
  | 7, 37 => 0x9b9feaaf40de37a61a23d6f60955fedf970d0a6e2db4f2da605c29b61adbc175ad8e180a630d5f4a
  | 7, 38 => 0xdd3a7f4f4ac14148239290f6890fd2bca6e00cb6a6f955c186c402984f490f385d5970a6e9588fa9
  | 7, 39 => 0xe41867fa43d3dfed7f97d583384fca7d43c9f170d32a02db8d7578b9c1dfea83c8234590f828d25d
  | 7, 40 => 0xef003f52a07ad70aafa1e761ce5dd9d2b28edb79d437cd5cb62d9f5d69d5d5213851d9c41d9d2b55
  | 7, 41 => 0xa7d52d986861d5cf8b69afc68aa60d01869175bd6affec6558c34beeadb5c2d7c4385871d5754b6
  | 7, 42 => 0x755c8e9af2d927cdb85495695c8c29e0a6ed2586756ffed61ca55d5f3dd9d2e239bae2e9723d7814
  | 7, 43 => 0xd5dd59b82990f10153d7b8a70f33607fb6af3630de029ce3d6bcb73c1ae2cb74a97748ee570f2b69
  | 7, 44 => 0x2d9d5862e984e6e7ac290f1d5d82abbc82984e60e429baaf49d2b1be86765c3847fa5da54b68237b
  | 7, 45 => 0xd3346d17245c03cecef688e30d3e705c1fed5349b0bd88d26b0a4b6618b6b8a5d61b242d986aaf38
  | 7, 46 => 0x7fbb9917930a5d5d3c3c8734e5c27095773873428ab69f66137f970d2986eaa342da2a755dc5c260
  | 7, 47 => 0xb8bc3e973fec3d3856608a8295c029977720a630ef570955d5ebbdbd57d284fcbe2dfebdf5261bda
  | 7, 48 => 0x771708221cf1ad77fb5f5c1d5a40298d3ba2d814822a02d83cc8eabe1365dcf4ad242972223f73da
  | 7, 49 => 0x7faabe87509add50cc29d0970b8986cca30cb586c8e34d5a709da6e0a76bde029db25d5c1d5a6e5d
  | 7, 50 => 0xdfe235c394f49dce04b67569b5c3a3d6f2d7fbbcaadd5bde95e2c33f760800d702da23d28298d360
  | 7, 51 => 0x2d8b6981f52dbdfe1003f7b61d3fc4a9a6b98352e0570dceabba586e00b68c1fed4fc17ac2987346
  | 7, 52 => 0xd1f702da5d5c2abd93e1d5ef7f821cbc9dff1a2a5c39b754b6f1e3490cb6e3a95d2b925c29b9ba45
  | 7, 53 => 0xd6b8d7fb732db980a75dea96175796dfa305c1709757090e39c8e1ce56342daff5c1709baab2db93
  | 7, 54 => 0x7fbccd01dcc1970cc986c19d5f226e755867738faaf50d925d7fa237f9e1a5429d42139f3caf277c
  | 7, 55 => 0xa6f539157095570f3f97823a3e0e9b770b661a43e4bc50f170e978baae2a5c0338d2a07557095760
  | 7, 56 => 0xd02187f9dc871f5e92a07ad869c21c7f833a6ee2f2b407ae7cd2b9f61a920a75ae8f540a74777dd5
  | 7, 57 => 0x8c170eba13b6f5d0ce7c954b6872a2ecf6be9570dba6e2d9d5e97e39ba92d2b85f8829f2f5782029
  | 7, 58 => 0xbca2377c29915fecb660c1bd39ba080cf92e6643755e1ca25590e8461aab0ce34765d50a7230f0b6
  | 7, 59 => 0x61aab7af8ee37dbe17922dbaa0a7247d69bd2bd9efa43de2138d223f91fea429b917b4d845475403
  | 7, 60 => 0x90df5ba65de54b6d1d610a4297ac14e03a6861c8618b6e6e5d5c2e277dfed2a55d0230619fe91429
  | 7, 61 => 0xd0e30a11eb0a4140cd615c3497f9d5772f2f71ebb8b49dbc030a4b65c3ba7fae8c6a1c8c21c76454
  | 7, 62 => 0xa7a3f4aab0a76aeb392e37b2a48b6f96f7f1e955c1705c270aafa59bb948d23075634d3d8697755
  | 7, 63 => 0x5c3327acb6a42e290f492db4a77d86052f6e88b6bcb4ad29fe
  | 8, 0 => 0xf9badf9d70e13eefa3edfb3eb61b847fbebeb570fafd6df3eafa7e8f9773eb4b6f9eab7fb73f9b73
  | 8, 1 => 0xfad70fc3e6dcfe4f9bf1fa7eaf9368dc029fcbedfb7d75c3f0fb3f1fb7f0e97edfbf5a5c3adf93e8
  | 8, 2 => 0x7fbadf5bf4e13f3fb6abfa7adeb7adfa3eafd570fb9c8f5d70f5fd6dc3f4723e5fa3f1fcfe6fbf70
  | 8, 3 => 0xfbbd6fcb73f1f5afac29fa7e8fcbf2f5ff0fb3a5fdfd7e13f65c3ecd6bd6eb75afbbe85c3c7f93a5
  | 8, 4 => 0xdcfd7f5eabf97e45c3e4da3f6f9fe8dcff7e97ede97a1fe35af1ff3618b6fbbe8fdb68fad70dc368
  | 8, 5 => 0xfcff1f5f7cfdff7eb7d7f93f55c3e6fc7effafe7f1ff0dcfedf9170eb784f93d75c3e9fc3e7eb75a
  | 8, 6 => 0xfbff2f977cfa7a5f9eab619705c3f2e1186e87735c373aaff3723c7fdf5aeb7f4fb2abeb7e8fb7ea
  | 8, 7 => 0xa7d7f1ff4aacb6fabe9d6be9f9ff6fd3f40a5c8fe3adf5f7cf93e8f9beff5fd7fb7e8e13e4da3ef
  | 8, 8 => 0xf9fadfa570dcfec0a7f85c3d6fc3f2e135a0a7a561bead6bf6723f0fa37cf5fe8fdfe6f5bedf9368
  | 8, 9 => 0xf97ee5c35a5c3d7dcff5fc970f93efdc3e95c3a5d6becf9384e94b6fbbadf93e8fab5a5c3e5f5bf8
  | 8, 10 => 0x5c3732db70fb7e9f5ff0f9b84fb75ae87e7e977cfaff4f9fe5e13e8dcfe85c3d7fd373f5beffdaab
  | 8, 11 => 0xf97adda3f7df37c5c170f92abf1fed61b845c373fe3add6be5fd773fabd7f5be5dc373fdeabdcf73
  | 8, 12 => 0xaaff6eb7f7da029d6bd7f1feff1ff3fdf7cd69fe5c368e94b6fc7c7fd3e95c3e40a7adfa35af5b73
  | 8, 13 => 0xfa1865c37cfd7e55c3737235ad68b6dcff3fa3f75c3e75c170fc77cd6970fabc7f91c8d69fedc3f4
  | 8, 14 => 0xfa170d6829e13a5
  | 9, 0 => 0xaaeab723a1aafa1aadc8721c8722abe86abaadc8e86abe87a1e87a1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 4 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 6 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 7 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 8 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 9 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 10 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 11 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 12 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 13 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 14 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 15 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 16 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 17 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 18 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 19 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 164 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 160 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 164 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 (range_split z4_96 z4_112)) (range_split z4_128 (range_split z4_144 z4_160))))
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
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1265 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 1264 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1265 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 z5_576) (range_split z5_592 (range_split z5_608 z5_624)))))) (range_split (range_split (range_split (range_split (range_split z5_640 z5_656) (range_split z5_672 (range_split z5_688 z5_704))) (range_split (range_split z5_720 z5_736) (range_split z5_752 (range_split z5_768 z5_784)))) (range_split (range_split (range_split z5_800 z5_816) (range_split z5_832 (range_split z5_848 z5_864))) (range_split (range_split z5_880 z5_896) (range_split z5_912 (range_split z5_928 z5_944))))) (range_split (range_split (range_split (range_split z5_960 z5_976) (range_split z5_992 (range_split z5_1008 z5_1024))) (range_split (range_split z5_1040 z5_1056) (range_split z5_1072 (range_split z5_1088 z5_1104)))) (range_split (range_split (range_split z5_1120 z5_1136) (range_split z5_1152 (range_split z5_1168 z5_1184))) (range_split (range_split z5_1200 z5_1216) (range_split z5_1232 (range_split z5_1248 z5_1264)))))))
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
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1771 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 1760 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1771 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)))))) (range_split (range_split (range_split (range_split (range_split z6_880 (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 z6_976))) (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 z6_1088)))) (range_split (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 z6_1200))) (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split (range_split z6_1264 z6_1280) (range_split z6_1296 z6_1312))))) (range_split (range_split (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split (range_split z6_1488 z6_1504) (range_split z6_1520 z6_1536)))) (range_split (range_split (range_split z6_1552 (range_split z6_1568 z6_1584)) (range_split (range_split z6_1600 z6_1616) (range_split z6_1632 z6_1648))) (range_split (range_split z6_1664 (range_split z6_1680 z6_1696)) (range_split (range_split z6_1712 z6_1728) (range_split z6_1744 z6_1760)))))))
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
private theorem z7_672 : ∀ i, 672 ≤ i → i < 685 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 672 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 685 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496)))) (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))) (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))))))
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
private theorem z8_144 : ∀ i, 144 ≤ i → i < 146 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 144 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 146 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 15 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (9871764993921027525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128154__k11_aux

theorem PEqualNP.Outside.V_meta_128154__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871764993921027525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871764993921027525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128154__k11_aux.upper, PEqualNP.Outside.V_meta_128154__k11_aux.lower⟩
