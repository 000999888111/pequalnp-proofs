import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128775__k11_aux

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

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0x3030303cfcfcfcf03030303cfcfcfcf03030303cfcfcfcf03030303cfcfcfcf
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf00ff00fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xf505f505f505f505f505f505f505f505f505f505f505f505f505f505f505f505
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xf5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c5
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x1010101c5c5c5c501010101c5c5c5c501010101c5c5c5c501010101c5c5c5c5
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xf005f005f505f505f005f005f505f505f005f005f505f505f005f005f505f505
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf003f003ffcfffcff003f003ffcfffcff003f003ffcfffcff003f003ffcfffcf
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xf001f001f5c5f5c5f001f001f5c5f5c5f001f001f5c5f5c5f001f001f5c5f5c5
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfa33f001fffff5c5fa33f001fffff5c5fa33f001fffff5c5fa33f001fffff5c5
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

namespace S_38
def pairsG : List (Nat × Nat) := [(4, 0), (34, 2), (4, 6), (38, 6), (34, 32), (36, 32)]
def r1sG : List Nat := [4, 34, 4, 38, 34, 36]
def r2sG : List Nat := [0, 2, 6, 6, 32, 32]
def mpG : Nat := 0x3f
def pool6G : List Nat := [41945288146944]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc98f37ffc381b0fd834a950169ecf122294bfc800aa7cb22
  | 4, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xab1000000000880000008d000000050a8000000a954000000022000000220500000005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21e70e3529a84d326883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x15a96dffa692
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c0c4c3b03b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 5 := S_38.noCircuit

namespace S_44
def pairsG : List (Nat × Nat) := [(4, 0), (4, 12), (40, 8), (36, 32), (40, 32), (36, 44), (40, 44)]
def r1sG : List Nat := [4, 4, 40, 36, 40, 36, 40]
def r2sG : List Nat := [0, 12, 8, 32, 32, 44, 44]
def mpG : Nat := 0x7f
def pool6G : List Nat := [39737641402368]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa607af2
  | 3, 0 => 0xeb31794cd2ecd3e785c1e5a461e037135929c5201135bd59
  | 4, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80800000808000000044462000000220110000000000888800000000044000000462000000200101000001010
  | 0, 1 => 0x111100001010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x850335733503506354033023
  | 4, 0, 0 => 0x3503
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa80ea54f8aea2b
  | 0, 1 => 0x7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a1f360f067162
  | 0, 1 => 0x7a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 5 := S_44.noCircuit

def isoMv_13 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_13

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (3, 2), (34, 2), (3, 7), (4, 6), (5, 7), (38, 6), (39, 7), (33, 32), (34, 32), (36, 32)]
def r1sG : List Nat := [1, 4, 3, 34, 3, 4, 5, 38, 39, 33, 34, 36]
def r2sG : List Nat := [0, 0, 2, 2, 7, 6, 7, 6, 7, 32, 32, 32]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 19
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2832d59f0accd343
  | 4, 0 => 0xfbf8623ce7213d63e08831c1da69abc9d0a42455cbccc97ebe58803fbd03a96db6fd1efd8bc539667ea6ce1f7be12bfa754820586ec2c0b36d592d156829b51132c2a91223a60008126e71a8
  | 5, 0 => 0xc4a547d2ba6e77ceb6f5a4a5a7119739a58940fea0788b9792bf07eb708f5669661cc8034bb5933c3e9727f5
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00500000005cc000000cccc00000000c0000000c0ff00000000fa000000facc000000c0
  | 0, 1 => 0xff000000f0ea000000ea0f0000000f3300000033fc000000fc00000000ffaa000000aa00000000cc
  | 0, 2 => 0xff000000ccff00000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x241988203
  | 4, 0, 0 => 0x390694104ec481ca9478825411c09411dc542912d42a5aa43912c409ca443a58a412c69409caa439528411ca64104a34
  | 4, 0, 1 => 0x81d2c41258d4104ad4
  | 5, 0, 0 => 0x8e51a544b3952a01152d4008e96244472a540209ca823952d5788e54a88e54b14072912803952a4
  | 6, 0, 0 => 0x11ca94
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9e240859c588180f88bf7588
  | 0, 1 => 0xfea3d561da63dfe077355014
  | 0, 2 => 0xf9cfeb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f0e0f1fc0001f0e001f01f0
  | 0, 1 => 0xff01f0e0fe031fc1ff1501fc
  | 0, 2 => 0xffce03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdb6b3943d8a9a924ce294fa0cb872bd7bb4da4f576e5fe7b702b27da630cbc932b9a4e761e5b4ca90e38f5ca0362f8470203b576
  | 5, 0 => 0xa7717904a25e47989b5b93198fe2317a8ac538fc76e5fe7b5e2627a43bfcf2ea385d57c42b6625b42b3eec7d195b4b5b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210000000801000a1000610000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x11288d0040
  | 5, 0 => 0x124924104
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_45 : Lower dom_45 roots_45 goal_45 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200002222, 0, 1)] (by decide +kernel) (by decide +kernel) low_44

namespace S_46
def pairsG : List (Nat × Nat) := [(4, 0), (34, 2), (4, 6), (4, 12), (38, 6), (40, 8), (42, 10), (34, 32), (36, 32), (40, 32), (36, 44), (38, 46), (40, 44), (42, 46)]
def r1sG : List Nat := [4, 34, 4, 4, 38, 40, 42, 34, 36, 40, 36, 38, 40, 42]
def r2sG : List Nat := [0, 2, 6, 12, 6, 8, 10, 32, 32, 32, 44, 46, 44, 46]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [41945288146944]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 2
  | 4 => 66
  | 5 => 103
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa262d9ec675d1c65
  | 4, 0 => 0xef44c032e8e6ed7ae73a5269e501c3ece1457642df33db86df22924cde28e1b7dce5fb4ad9a9aff1d7690d3fd7095bc3d435f990d3851490bbc3a1c3aaf7d767a4b8d5f4a41c1125a3a6f4d999456f6594f9908f943b30ff93c8815a90721d768eecac1e8af52f6b89aac2b3842a43688195e58f7ead555d7d11827a7bc1298c7b808365798516377794946f720f95905a52c66f594a0a50528e42994e51726a4b1f3eb2428609784260f14d3c9dd1c73b3fb79e3adc276434779e563434b7eb30c8fab126a8dd62268ec3b4212bef571e8611741e104b6d1c52a9351bcebb29120df76a0af695c208a8b5860750e5a5032bc77b014e7e2700c5375000477dec
  | 4, 1 => 0xfd50a18bf9b2b7d6
  | 5, 0 => 0xa8203baea6de12ea9f9010259445a1e2935719a090721d768fba1a448f6b1d3b8912e53c86717dc48384e4dc823c85848215700f7e0f09c87cbf97797c9882047be91e8b7bc1298c7a71b73d76443b81757a2e4074064b227364819968a9d461662cfb1263fdd86e61d03a9161c522d95fd4c3135c534c865388206b52f402aa5283076352812030517273c4513395144d0619584be646484a21cfc94615bdcd43c997ca40681af13ed72c813d79586a3ce666dd395a3e7631c6ecf228ed383826c04d27265277da2570dad82251dd66223dc729216495ad21435f1c1f950f771eb48afc1e104b6d17f5e8b415e03c0d12a8842b0d2b962008a8b58602d28e4a
  | 5, 1 => 0xffaf160ffdb6ea1afd7e32fdfc52b44ef6d5c643f39f068df0787fbceeb7c68bed698920eca219e4ec9d8a3debc7405ee97fda4be71ebf28de1ff3bfdd621777d78a43d0d588cbe8d2ac9b42cd70490ecbbeb87bc9cdf2d7c8ce324ec42b66f7c35f6814c18ebb72c1821dfac142a8a6bd761e53bc11cd67ba450a95b92e31d3b3a3e120afb38d32af86fed2add82a4bac5b00f5ac0bf34ca85b3c40
  | 6, 0 => 0xd9456f18d2ed3719c59b7b69c44c091ac01e8d5eadd82a4b7bc1298c72c78a1561d03a915fba8dea528307633ed72c813743dafd3677dc1a12a8842b
  | 7, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000044440000444428280000282805500000055a0a000000a0b54000001540222200002222050500005050
  | 0, 1 => 0xa8a80000a8a9414000010102aa200002aa2000000005555aaaa0000a0a1414000000002aaa00002222505000005050
  | 0, 2 => 0xaaaa0000aa89551000000002a2a00002222555400005554a0800000a08141400001555400000002828001100000011
  | 0, 3 => 0xaaaa0000002355540000141428280000000555500004444a8a80000000154000001541622200002020001100005555
  | 0, 4 => 0xa0b555000000002a2a00002a22550000005555aa880000a080015400000142a8280002a82d50000005000
  | 0, 5 => 0xaaa80000aa8911100001151428280002aaa9111000010100202000022220000000155122a280000000505000005000
  | 0, 6 => 0x8a8a00008a8b55540001515222200002aaad55000000000000a0000000b55400001554000000000888d55500005500
  | 0, 7 => 0xaa040400000406aa800002a80555500005550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8304c20403
  | 4, 0, 0 => 0x1da201408805841c2645434221845d608841c2548408614c41d40934092051408840c408114c41c23ce434214c42ca04441c908841c61444
  | 4, 0, 1 => 0x8a067404510c498d08841c294841cd908458221341e308841c806241cd84541e020641c23d347c221042c2299478205d47026c841c21504
  | 4, 0, 2 => 0x1c222c42c228641c222b408806a41cd8484716088434222a42c228141d520442cd08a40a904547c220142c2a0147cd088498220141c20454
  | 4, 0, 3 => 0x1ef08842c254a436420c41e004541c8644458221041c222e42c206d458204541e02194356085420610c41c25454088a41480804c409520c4
  | 4, 0, 4 => 0x8864c42e02814
  | 5, 0, 0 => 0x16088050b1c22065356088054709b20151c2548055e1c2201500d582210708807151c804431401c254841c228115701c204552c7088054b1cd088500204531079022015
  | 5, 0, 1 => 0x220131070881855c0b088054d08804c500d0883107c822815007206110220131151cf201115c1c23c851c2201154784220151c2488054734220557073422147c820455
  | 5, 0, 2 => 0x2c780805401c204541cd08115401cd08541c220a194223504c5c070881947d022015002206310708114c51c220a0547088073508f201314734220a52c220a0547088a015
  | 5, 0, 3 => 0x707201114750d08852c220131470b70455d8708805402c2281490220131401c218541c23c11547c8220652c7201114708805051d608805401c221041cd08841473560885
  | 5, 0, 4 => 0x702201314020110c45c7088054708818c51c220e054b1c221955c7342214709520a51c2201454708115d51c8045114708806d51c2201314750220151c23ca054734220c5
  | 5, 0, 5 => 0x88281315c1c20455c0220131401c114442c708a054708807a51c22350547088dc151f9088055e1c20455e07088054720a04451cd08f214220114c5092201314b1c20455
  | 5, 0, 6 => 0x3208804c51c22019d4708805d51c2213054734221351e1081154708807b5
  | 6, 0, 0 => 0x1c220641c23c805401c220141cd08805401cd08841c220131401c204541f208805470882815c07088054008804c41c2201155c1c22015007201110b1c22015
  | 7, 0, 0 => 0x1c22014
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc972dcb88d9f3443260a34b2ef
  | 0, 1 => 0xb77cd10ebc800dfffcd10ffc8d1d
  | 0, 2 => 0xffcbaf2b74bfff2040d1d003450d
  | 0, 3 => 0xffffff2cb8bff2b74b260a34850d
  | 0, 4 => 0x3ff2b74b26debc8d9fcb8b260
  | 0, 5 => 0xffca8d2cbbd72d48b4000ebc8d10
  | 0, 6 => 0xebcbfffa37ff70020bf7d0037ff2
  | 0, 7 => 0x35220fdc3fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe017a90f8c397f18fc68a15839c
  | 0, 1 => 0xf17bc14f1f807ffe73c00f15bc1c
  | 0, 2 => 0xfffbc00f15bc7ef073c7f0070381
  | 0, 3 => 0xfe07fe30e03fd6f003c6ba0503ff
  | 0, 4 => 0x18fc00f17bc7ff070394ffafc08
  | 0, 5 => 0xf1fa8770ffd7880ea407eae03c08
  | 0, 6 => 0xafdffdea1ffc000e0fc7c00a7fe8
  | 0, 7 => 0x5c3a1f1a3ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 60 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 60 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 60 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 60 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 4 => 75
  | 5 => 103
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd46f8d67d438e043cffdb45acc482b35c7d1e963c59b7b69c4028729c35f6814c01e8d5ebde27a09b4ae54ddb49e4f19b0bd9657ae29c136a8f2c810a8acd32ba6bf9231979cadd89582a09d921fbfcd91c3ba288f6b1d3b8bb374bd82d26c548282ce867fb4a5e77aa7f00e797775547791e39276443b817585ba1870ae720f706915916da605626b3184046b0c4e7167c56093662cfb12627552945ffd3f5e53f1ebab528307634d0619584ac4eede4abdeb404788016d3e621d493d3981143c3f40873a6a40d63677dc1a3376368231048aef2edc15c9295f27be2939bca8261893f322fff47b21435f1c1f842da61f2db7d519d8063715c320d705787dd7
  | 4, 1 => 0xfffb9a7ffdadaf90f2cd19edeeeb6a79ed39a5b4ec9d8a3de7209c32e650e1fce18dea38d9456f18d88bcf21
  | 5, 0 => 0xaffedfb7aef6d577abef454da87b625aa62d776b9d0f5e1e9b4ce1c895cff3bd939898f792691a79901b3f288fa0640d8c6a931a7cef554278b285c777418a417496914d73140e8572c78a1570691591705d0d966d4a9c0a6a5a76ce68e2efd2666241e45fba8dea5a3d9fdf5720b1b751728feb4f74639e4e4f4b854bb57d294af808c64aedceac4788016d471eeb6d4278ca713a4382033743dafd371afb2f3713f7913677dc1a352869cb3369385531e6a98a31af75a2319172af30faee0f2edc15c92b13c02428346dc227b2434b1f089df51b93d66019d806371616e8551045286e0ddf2e570cc8905f0a72a17e089b14a3087d073903b1bcf701b29990
  | 5, 1 => 0xff830720fa30fe24f8657d95f6fa95a9f2cd19edf007c948ed24a999ea8adb3de7b720d2e6972ac8e3a3eac6dd72ead4da1dd4ffda16d161d9bb4256d97ab5ead96802f2d9456f18d7f5fcc9d68f79a5d58dc69ad3fdc7dfd2ed3719d1deef99d1b98483d096ee9bd08a9c1fcc5d2063cbb11798cb7fbc56c70f3051c59b7b69c44c091ac28cd7a4c01e8d5ebd0fe999ba375f73b5913e77b4ba7168
  | 6, 0 => 0xf007c948dd72ead4d97ab5eac28cd7a4ba375f739b4ce1c81b93d660
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8110141100051000a1010a1000610106100000008410102101000018010002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x25a55985188005872457755365143210
  | 4, 1 => 0x84328288289501619191b3633867962b
  | 4, 2 => 0x96506665522
  | 5, 0 => 0x52599b25555752255782622255222505
  | 5, 1 => 0x20c96555352688322252359585526975
  | 5, 2 => 0x53252557522225525352225222252222
  | 5, 3 => 0x5525550
  | 6, 0 => 0x5252252
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 66 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 66 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 103 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 103 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 8 := S_46.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (3, 2), (34, 2), (3, 7), (4, 6), (4, 12), (5, 7), (5, 13), (38, 6), (39, 7), (9, 8), (40, 8), (9, 13), (11, 10), (42, 10), (11, 15), (33, 32), (34, 32), (36, 32), (40, 32), (36, 44), (37, 45), (38, 46), (39, 47), (40, 44), (41, 45), (42, 46), (43, 47)]
def r1sG : List Nat := [1, 4, 3, 34, 3, 4, 4, 5, 5, 38, 39, 9, 40, 9, 11, 42, 11, 33, 34, 36, 40, 36, 37, 38, 39, 40, 41, 42, 43]
def r2sG : List Nat := [0, 0, 2, 2, 7, 6, 12, 7, 13, 6, 7, 8, 8, 13, 10, 10, 15, 32, 32, 32, 32, 44, 45, 46, 47, 44, 45, 46, 47]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [12262839156742]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 49
  | 5 => 602
  | 6 => 877
  | 7 => 221
  | 8 => 18
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x782d2c63
  | 4, 0 => 0xfc1de804f99b3deaf81867c6f2c614bbf1c757eaee5dca5be88f69a6e3741535e3684f01e3625a83e1d5b799e1b50685de6fd55fdd74335cdc9b3188ceb3d8e8b20a03c8aed0275faadff323a164b6849bffe60d95b687818dd9634a8cc465038c7c09668b326c498af7821e834c2af581868e0c7f3aac857182d48f6cb790a86a2db3336496a9f356e6424d525e8cf24a23560545ddde5e43318c0c3e2cab5d29ec00e92010c4e8156652141428c8f510522f360ab84df505ee850a049af82c03206506
  | 5, 0 => 0x1a522b411a4225c61998235419649d6e18a338301872759f17457dad16d9d47c16a592ba16057a59158e386d152466ee15079fb514b13f741438977413f7efef13c8919712ebbe1c12c036801146af3010a40bcb103eec591015429a0f9e5f920ee7fe4e0ee41c260dfa26d30de3718f0d5325160d1739410c5468450bff5b700b46ae390b3118be0b151dae0ac7cdad0ab94ae50a1c01eb095e19db0914c5e808b6626c084f1f0608177a01076ddeee0747e3030746f60207090e6e06d921df06ccd6fd0658bdcd06441ea30631958a05f0401c05c7858705880a45057a131d0549e2380485674b03ac103d02dbbeeb02398f4b01fc58d1016d2efa00199280
  | 5, 1 => 0x36d82b1e35906ec53520f4cc32b092ed3229ec46320895b03205c75230e3b00830cc5e3d30bdb9563038e46d302e43bd2fca71b62f936e132f3bc0892f34e41c2edcf2172ed662032eb5d9502e63893b2d7b06222d17552e2c84265d2c7880092bf6e8582b8300402b1c8e582b0367d12aa087432a918a3c2a665ef02a5ee4712a1deb982a15dfb129ef0015298daff02987af7529810a7d292afd5c28f8a8c8280f61fa275e1a77274b70e626691b292660acd125ef35b525becc5f2596166c2561f0002422a569222432d72171efed1ff963121edfd7511ed9e09c1ebc75321e49232f1e2c802d1dad75611cef924d1c7ee21d1bdafb741b5de11b1a7e9e34
  | 5, 2 => 0x4df15e9b4dd2c0414d5143754c35511e4c07c07d4b330f534b2ca79d4b258bd14b0e1a554ad874504a05dea049cf9d1c4958a8ec493ae261489401094879b2fe4840d624480b578a47e9e5fe47c3610b467097bc4662ae5445a4e71b4580a2564564ccd1450f542144cbefcf448eeb97444fe6e7443fd474438c95eb43684885433d92ec432ab0f94167330e41550f2e4141485c3f9a50293f5296dc3f04e0903e2c55fa3daa33703d836dee3d087ef33cb993013c8bb1283c71a8673c41207a3c26e0a83bcb04273baee2a53b8cd33339e1ffc039b41dbe396a2a6c391743d238df609938bfb3fe38667e66383429d237ef7c2437a04152376910c0371968e7
  | 5, 3 => 0x6be197446b52e00e6b3fdad06b2fa5ff6b24ee766a94ec6c6a12b4df69ff10a869fd547769c9f28f69c5d2d969962f9b694c8ece69443b2868bae2d46850baa16845d1fa680b206a67d9faa96780c55766436e3e658aff84657646a964b066606498c3b663be1c9f6292445761fd1a0460e88cb460bbea63608da5426061497e60075f065ec6ff6a5ea5967c5d262efa5ca73fbf5c8d5f105c5fd73e5b32632959415faa590a50f058e855e558442adf5746d89455d95780546a949253bb46c25315853d52bf233952ac5d35529db1ad51435178509d6fe650382722500d447f500374ba4fe8550d4f5a89384f1e265a4f0665304eb89d394e8d93fb4e40619a
  | 5, 4 => 0x8c322cfa8c0fe4ea8b95498e8b176df58ab6297f8a85ddb28955134d89125e9f889a737e888e6b62882bf8aa87fa92dd868fb89a862daff88583e3d284d5206884bac38e83bdea8c82d45711828dc63a8268d011819f8601816e7ef880e4f0bf80d9c0e1806cdcfe7d11c0d37c7276de7c33ec367c1a8e5b7b79a8ca7a54369479befb3779720b46788753af784bf067783921f9780fbf7677acfb4876c3c1ab769300697628110c75e0186375aa528c751e4fe174edd064738d6a217345b227732d4f07728fc4e9721f0a177182d48f707d43696ffde5bd6fdbe7c86f99dfc76f7116766ebe3f976e6982686e3102d86d58bd9d6d1fc2f36c7e17916c61b004
  | 5, 5 => 0xa8446f49a762634ba717455fa6adb0c4a66d0624a60835a4a5bf7ca4a5958066a52c050ca4033c8ea325498ea17f823ea17ac769a123a5bda101d3b7a0d8a9069fade4849e9b53f69e7e4be59e6cec659e58876e9e38022f9dc84b499d96d0bc9d4a7ffc9d151b569d02ae579cf7cce39c1b97f19b81ed5d9b674c129a88adca9a4160189982024798c1af9498b2db8e98909986987fb5f997d1885697b21afc97722fba974ed1619741d52a972b26c196e5f8a99531f7da94509e0b943c734a93275c5f92c444ad91fe179e915a797a90bf5e4e9072637a8fe3862a8fe1b8718f8d94698f04dc578efc81258ef916238e01fd808df1644c8dc0b1848d667ebb
  | 5, 6 => 0xc8d56905c881c216c87a6815c83c2aa3c7f71a84c76cc079c66f47bec59fdd94c547e5adc4f26c57c4bd3e1bc4af0601c498709ec3fe3812c2ffb179c29dab58c280601dc22c5be7c1f65c35c17a19f5c14cc68bc0f71936c0ba39b0c096bcfcc0297950c00f13adbf7682b7bf2928cfbd9478cfbc5c0125bc4b0027bbef3a38bbe20ccebafacdc2b914ca12b6f301fbb69de455b5261f16b4fa4e18b4c2b708b4404de7b41cdbefb3332431b32d6b33b30cfbf9b28e0952b2162efab1c55dadafca5193af4ba5faaeb12c28aead08a3ad04a7b2ace8dda8aca68bc4abd4e15aabc9d85dabc70a09ab429c38aaa6106daa7b9a60aa6d15c3aa197cc3a8a032de
  | 5, 7 => 0xdf734e39df7233d9df445298df144f78de788db1de2330cadda550f4dd214075dc47991edc2f6c6bdbc23378dafd710bda7ab639da500127d9f55093d9ec8519d9d28ff5d9cd21b0d8cf402dd887973dd805ad10d6381978d5e1dad9d57cc80bd56f2b16d4787991d44b8ec2d425135fd2b703e7d196c956d0fd917ed0dc1ff2d0961ebfd0884795d049a55ccfdcc9b6cfd5f73ccfc9e671cf839dc2cf4b6a6ecf4a94b7ceb4ed9fce9cdcbece82f9bbce7cc277ce4ff056cdb49a19cd99b756cd2331e6ccf6d622cc971423cc81b72ecc7ecfdfcbdf156ccba3a58acb690f9ccb18da3fcac2df5ccabab982ca474afaca429e7ac95d37bac922ebb4c921a2b7
  | 5, 8 => 0xf7089d99f6acffcdf691db94f6621ce2f5678d60f549e641f5247a5cf4708f33f3e8be14f3e517daf39aaa7bf2ab1667f2816ea0f27d1ee6f23e8829f210bb7ef1ee6db9f16ea580f0de3382eeadb4e3ee23610ced6bf1eded3ccb9aed24a43beca1ad45ec831afcec567e27ec205da4ebfa5b73ebdd8211ebc5012ceb831a28eb57c156eac6ef4deab58064ea6f1e51ea4a9a1ee9ce3730e934f265e8d987eae8cb9e82e8b01affe8a3cbc8e871798fe766cf93e675ff27e5a49bdee591c219e52622c9e46f872fe4249d1de3e2ad98e2ad2aa2e26abf75e1fc8ae4e1a2b278e1508f5ee14a9f32e11c5833e0a3f5a7e0729c5edfcd4ecadfc13ab4df9fb5e1
  | 5, 9 => 0xfffdb1f0ffadf253ff79aeb7feaa4e2cfe66141efe2413f4fd698404fd5ee216fd2a4323fcdd6b47fca772f7fbcb5011fb9ca11ffaadc5c5faa22954fa58734bf9ca0445f9c76c4cf9b0e6f6f9ac2fb7f959f1a7f8fce5baf83884c5f81fbd9cf7b0798bf74fe9ca
  | 6, 0 => 0xf8f06500f8615460f3319780ef71fbd0e9260530e4f62200e2d8fd30e150ee20e10540d0df5eace0df09feb0db932610d2566cf0d245d2d0c788f3d0c2abad20c1b28770b5883ea09cc2b73098d5987098b4d3708d6c138088e27220818001807bfc32207be6a5207a4266d07a136580759537606e930a406e2258206c7cf5b06c32a4b06653d6605f9c9dc057b9d40054868320515429d05106da1050397dc04faec7604d7b684049b181204985a810472150f0407bc5e03ee22d803d4f20103d375ba03c96df003c0b365037738b303649d700336b4f7030566b202e92d5f02a6ed8f02770a1701d958e901c4c38e01675cc8005880d6004340da00345dfa
  | 6, 1 => 0x215843ac213c51e8213463d420aa23b720976a3f207e978620745a8a205d31792034cc341f9ac4421f54fdd01f17085a1f1104d71ef562e71eeef0571e2cc11c1da25f031d8fa3e31c0fb4e41be5e37d1bd57c1e1bc2c0fe1b6caeea1b2aa6e91ad010b41aae3e671a0f20a519d2f71819d207ad19a50bc1197bea01196b3a75191063d419032dcf18ea9ed0189ea74d1857927e18423dc017ec674a17d9327e178ca3f4174380ef1702a26716f9767916dcb76215810085155ab9b1148adb76144f80bd14313dd813f7efef13f7b20113b41da0136930db115be9351121b06f11190915110ad0fb11004498105f43380ffa72b80fe6b86b0fc1b9c60f9401e0
  | 6, 2 => 0x313427cb3114aaf430faff2530a95f2830806817306ffb0930698f8d305d61bf30378bb42f4eb1ae2f3d4a832e8be8d92e0f00bd2de2532f2dbd3bfb2da828e12d631f822d532f8b2d4c41cd2d3cedde2d3294692d2f73e82cdeb0ac2cdde00d2ca4a0512c88d5ba2c304d382bf6e8582bd5ac642b101a7b2a6970f02a636a5329d8db792976bc8a294aa1af291d929428a287f5285a061d279f064627931388272ff80426b5e28d269eff10269abf66259fd1282565c534256128de251e7d0d24c2ec54249ae5ff2439f04923e4002023c42f8323888e9f230ba683230b5e2d22efc18422ce031a22a4b1e52289222f222a145e2202185b21ba2313218fdabc
  | 6, 3 => 0x4857c01c47f435e647e8a48747e8534847197e4346681c994625a08e4590cb5a451d23e14508c8af44baf29444107d1b4380ce2241b3eb3d410e06354033be4b3fb451303f97fb103ef2899c3eddb7a43ed68a613e5d9c193e2c55fa3dedca803d81b0ca3d09a77c3cdf32003c07e5713c032a9c3be0f7123bac08f03b71d4df3b6bce423b502d9f3b2eca0a3a3f46a139a4f1fa390e616638eca30a38901a7f3844c2de37f4eda137c2f41c37b7416e37a4360f3795872736ea1f8436dcd79e3579192035745e4b3549d974351d3c9f350f8dcb3502a11b34d1b74734b3aec73434db8e34024d1d330dd1cc327bce6b325198d4323503ea31d28e0831c4a339
  | 6, 4 => 0x583998ef57b4db17572db98e57063b5156d3635a56c9ebf15691f74f5619e38e560635705601bdda55ca7f0955b867dd5547a38654fcb94b549adc595474e47a54070b6753d1407f5329f93752a80c8152045d9a51d82e46518896d5516ee2145166051e515d165251307d8e5127791150cd2efe503fa742500522014ff25d8b4ff01cce4fa254d74f9403b04f639aa94f11441f4f0665304ed135334eb610b04eb204dc4e5823cb4e383f1c4e2339e94e15e30c4db1e4d74da6c2214d934c634d39824b4cb46cdf4c1f97ab4c07c07d4b9b78614b4df22b4b10ee594ae015c34a9409a14a91dbf44a52b4c649c118cb49810f464959126b490921c648dd25c2
  | 6, 5 => 0x6bc49fa56b87e83f6b3fdad06ab072526aa4c81b6aa0825b6a8a9e796a5dcb8169ff10a869eff9b369a63b1a69253ff1691ea66068bd3f0668bae2d468a5529a68a3053268405b516813567f67542b2d66863ddc6621d6276595a3c764792bf7644ab05f643589ab63d3333062bc853c62ae7bae62774603626bcfdd62657a41625573a061ff62d061fd1a0461df72e5618031e8617627c16175a4766110d3f660ea4df760bb1e1060aa631e607aa47e604338f95fe0e1985fa26fc25f7f8cde5f606f985f40a30b5ec168625def90a85d6620b95c22adc35be1c3575b5b18b55ab8edb05a8973355a5a26515a017e9159ba30df5966bcbc58fc99d558d3cb9c
  | 6, 6 => 0x8006dffd7fb5da817faaf1c17f17c1d87eb220f07df748e37df175d97d31d4147cb91d7d7c33ec367b79a8ca7b66be5e7b506fd779d88529796f9388795132cd784909577806be567762f039772f819276b18e8f768796e8767c2672765bb4367634a67375dcd57775aa528c759255ae7553144e7523b3c674fa615e748de4507486cd1e747e720d7449beb874420e797439b31173dc82a673863169735f9a8a73372e6a7285ccc0727e0865724e6ded72055ae0713e2e7470cb5ef370b12580705243b76f577bd06efe7c0e6ef5b3206ebbc7d96df6530a6dda5ec46dcdbae76dbd23096d91828a6d8a98eb6d828dc86ceee4f46c97dbdf6c5e2ff76c297025
  | 6, 7 => 0x94c31c5a946a4f0c943492ea93c45f89934bd77f928514f29254590391cbeb6091b409b191356300909c2ce990798cc48fbc6f908ed1f3ff8ecf4a048e97a4ff8e120e2d8dfb86978d3fb05b8d33799a8ce156808c8eefb68c452b488c34bcc98c14c4578c0fe4ea8c0363808bf7a0a68bea8a748bd521648b5201d68b2cae578b117e1a8ad519ba8ad0cf538ac156f78ab6fd828a877a328983a419895fcb728903ec6e88ba974d889245b987fa92dd87e15c71876feb4b86b7df41868500fe861ebc8f8602c54d854b3ccc85080243837e02d8831acfd782fcd506829b06fd82561b7f824dc20a81c51719817b0ff28175233c814decf280b2801280183b37
  | 6, 8 => 0xa7275761a6f38deaa6c286e1a6b44ec7a5e93a6da5bf7563a541ae18a51d6ca5a4e60e66a4977c21a4405a75a432aba1a3f2927ea37fac28a37f62bba3192b81a2ca993ca2869209a265c8bca225fb69a1c67ec7a1605e2aa149cc72a0f9272fa0e6a185a0ca68329ff7813b9f48979b9f461f919f2c444a9ebac1659e9b53f69e0de6089dacc51c9d908bc99d7bb4b69d4d8f379cc5f8c49c738bb29c3b81269c0ebb329b5023a29b4ff8989aa6a8cd9a682f619a41d84d9a2683d39a13ea639a0c505d99d0481498cbe07998aced7a987e188297b7a72297a4b185977e344197419c1496e00a959653a0bb95e4b40f95c08a00958e356c953b45e194d2f809
  | 6, 9 => 0xb7f046b8b7e37ecfb7bb1875b792c4b7b6af4d5cb69b6b44b64c5587b625d094b55568f8b548be64b4faf66db4a0e42eb47f72a2b42fdccab40974d9b40686c5b3dad92ab37bdb7fb3660459b35baae4b1ef0574b14c4011b022228fafd31f90af7a2840af42f712aee17f6baec5077aae966fb7ae8418a5ae6c860dadfcbfb2ad97b2e6ad76142dad675019ad4ada1aad1f0b18ace65d5daca4cea0ac0f1778abe79f95abaf0cbcaba7a302ab9a6d34ab7df735ab7b5c23ab55f23eab0b1150ab0a75d9aaf71750aad7ebbbaa2d73b0a9fc634aa9ccda4fa99e7e27a9213dcca903ba5ba8c52d0da8bc6d4ca86090cba85258b1a8446f49a830d3dea7eccc30
  | 6, 10 => 0xcaac5fc0caa3edaaca46345cc9bbbb9ec994d2b2c93e3c83c917ea96c8d70ac5c8ac770cc8795177c86d1477c85ed0eac7f6e972c7eccc91c7d4cd02c7c7efcdc7853e77c76cc079c74b07b1c6a69a68c66d1c0dc62d1fb1c62a068dc629e5e3c607ea1dc5d27ceac59fdd94c528ea76c401d3aac3d253cec3b87e89c357e8b6c23a71f2c2125477c19245efc15229b0c1002136c0bda2e7c0492408bfd1519dbf872fe7bef0c002be7e781cbe78a512be2defa8bdf8ab5dbd3900e2bd0703b0bcd172c8bcb223febca2d123bc865b24bc610cc3bc2bc878bbb3b2febb6c1dfdbb3ec8a9bb23209fbb048fe3b9f6c2c1b9a716dcb98aedf5b978d329b87c3041
  | 6, 11 => 0xe35cd0e7e3503fede32707bae2872adde24bc43ee20d5fb8e1b28e27e18fee02e0ccfef8def079bade9890adde14f91ede01ee93ddfc4f50dcf4c96cdc937261db5b38d8db53cc3bdadb1cb5da66b141da611c08d9f4505dd9df6eb4d9b54f97d980e957d975e03bd9530fb2d94d0915d9043403d7862ccdd75bfec9d6a84183d65a220ed64335e3d62a2680d6193349d6132cacd576c1fad552cbaad51caa6ed45db04cd44c5064d3e9b7d1d3cbb645d3a4fc4dd2a1b611d28898b1d23ce591d2208c28d1f173f3d1b99176d0f2b722d0d77415d0992a4fcff923f1cfb36c8bcfa5de0ccf015c81ce3e9c92cd7e1958cc6c01a3cb716e96cb04c029cacaad48
  | 6, 12 => 0xf595a21ff54eb6f4f530d19ff4e82afcf4901f81f408c8bff400a051f3adac55f3a3f83ff37aad20f354282df325453ef322a839f29851f1f2015edef1eff7b3f1ef7f8af1e0c970f1ca699bf0d95dd2f05ef8d9f0229ca5ef4c642bef45b81cef1d5d0dee333cbbee109c96ed3cea53ed2f832aecebe0cfecc9bbcdecc23657ecbd7b82ec6659d6ec01a681eade76a9ea95a7b2ea7406aeea67de6aea030deae915f72ee8d6a46ee8ce0860e88e90bce871798fe7e5fc7be7b2acc4e75bcb49e74d932fe6e9c338e67bde71e639e31de6127fdde59fab81e580b04ae57e26aee5068cc0e4f3e996e44eef13e44287ece418a723e406db61e401a197e3eeff18
  | 6, 13 => 0xffbce903ffbb9eb3ff9a79e3ff4da023ff4505ecff34b605fed98dd8fed4d303feb51ee1fe93a442fe92a2defe8b9df1fe7db157fe617804fe4d396bfe35f934fe0c4bc1fdeebbcefd1ea46dfd07f01efce83bfcfcdfa76dfcd9e891fc8fb34dfc8df180fc23210dfc0d788efb920dc9fb51c188fb45fe2dfb37e22dfb12c488fac8fe66fa949c83fa8eae6ff9791b48f96aff48f8c7b99ef8c1cb8af882e948f86aae08f82262e4f812dd0cf7acfa99f729afb4
  | 7, 0 => 0x47fb747d47e3055c4630b008461675fb45e89c5642aebfed428384d83e8882fa3d1f024d37397a4e36dbc100365ed8e4362a5f5635ad773a348c7616346a59a634024d1d316976a130dc03ee2e6961b52d532f8b2d183feb2b3f99ab2ac37c4c2a8e380129ce8d862966ff6c2511bce522e1e22b21de4b08208b28801e8492181bd883b61b5a941e19fcdcbd19e066be193a5b44187d2c3916c30054137fdc2e12a2c9fe12550207117b9b0a112d08c510d5e71910c838450fdb77810f49110e0f37dd2f0d8eb3d30d7c2e290d066b980ca19b180c0f34a50bde243f0a4251c0094cab300909185608a447d606779f470612cec705427a1e0345a239008b727d
  | 7, 1 => 0x86a4ad4985a5f07884ed1f2282168d297fe9b84c7f841ff87df175d97db73d137cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7b86ccb67ae4eec479baf3737946e4da7620d9db7377b226735d5bff72faca0a719924807167d63b6f9af3566e5a50326dfce96c6d6cc8776cee0d7a6ce020e06c512b576b6f1a7c6b6a5fa76b4aab856b133dfb6a6fe81769b431116975341167db8ad167cd6ed1672a292767243b1366e558d16631b1d6651875ec605f724c604338f95ec168625e850c2e5cf4857d5ac8c95f573077e95507063354ce01505494817d53e31fd350ae33c75014fdb04ff25d8b4fd121974e481acb4caa10e14c7768a74a08bc2349425546493d8c3e
  | 7, 2 => 0xd5fa3812d2ad1fe8d0e03d03cfd813ffcf73437fcf0cd2a7ce0b311acda6609acc6d2730cc0856b0cae5c4f2ca851d4cc6174aa0c5acfdc7c095c867c066cd23bfd1519dbfbf85dbbe046eb8bdc60a32bdc0bc7ebd52b618bcb27791bc9aaea5bc85a972bc6664ceb9e02942b942854cb8b5244fb7e37ecfb7009315b656a56fb623ab40b3515cf1b0165ac6aee8949fae962dd4adb9fa1cab6c1705aa0e7879a8076183a79e3fb0a50cf6aaa413b06aa37fac289d8dc9e59d84e4199befbffb9a099c7098cbe07998c5d9dc96fefd949560f3aa94ef92c192ce85cf913072a38f1eaed38ebfa1028db76d598d4355498a37eba78a25308787659d5886b488f8
  | 7, 3 => 0xfd31b98dfcffa936faa79ad1fa4cf9fdf8333900f7ce6880f7ccf55ef7c23afbf7665bf7f75d2e2ff71d06d6f670dce5f3adac55efb05c7bed329c60ea5d9077e951ac40e4de95fbe35cd0e7e1e8a0f2df139509dd60eb97dc9e6a1edbed0874db51547dda8bdfaeda270f2ed88393c4d70574bb
  | 8, 0 => 0xec19ac9ce9475e4dddfd62dfd975ad84d37ae575cec1e1d5ccf4fef0cb56f506bcaa8a547f3856a27bde9db278a4c1493f42ac8c3c6da0a33c08d0232c66de410bf0396e05616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0c00000f0c0ff000000ff00fafa0000fafaf0f000000f0fcccc0000ccccff0c0000f0c0f0f00000f0f0aaaa0000aaaa
  | 0, 1 => 0xffcc0000f0c0f0f00000000000ff000000ffc9c90000c9c9fcfc0000cfcfffff000000000f3c00000f3cfffe00000000
  | 0, 2 => 0xcccc0000cfcfc3c30000c3c3ffff00000033ffee0000aaaaff000000fffff0f00000f0c0ffcc00000000ff0f0000ff0f
  | 0, 3 => 0xffcc0000ffccf0000000f0f0ffff0000f0f0ff0c0000ffccfafa00000505fcfc0000cccc00f30000003300000000ffff
  | 0, 4 => 0xeeee0000aaaaffcc00000033f0c30000f0c3fffc000000000f0f00000f0ffafa0000aaaacccc0000333300330000ffff
  | 0, 5 => 0xf0f0000f0f0fefe0000fafaff000000ff0f05050000fafaff000000f000cccc0000c0c0fffc00000030333300003333
  | 0, 6 => 0xff000000ffccfcfc0000fcfc0101000033330505000005050f3f00000f3ffffc00003030f0f30000f0f3fffe0000fafa
  | 0, 7 => 0x3300000033ffff0000ccccffff0000fafa05050000ffffbaba0000babaeeee0000eaeaf0f00000f000ffff0000f0c0
  | 0, 8 => 0xff0c0000ff0c003000000030cccc00000000333300003f3fc0c00000c0c0030300000303faea0000faeacdcd00000000
  | 0, 9 => 0xfefe0000ccccffee0000faeaf3f30000f0f0303000003030aaba0000aaba0f0f0000ffff000000000f0f00ff000000f0
  | 0, 10 => 0xfafa00000000cccc0000c8c8faaa0000fafafffc0000cccc003300000030cfcf0000cfcfcfcf000000000c0c00000c0c
  | 0, 11 => 0xff330000ff30cdcd00000505333300003030cfcf0000cccc00330000003fff000000fa00ffff00003030cccc0000cdcd
  | 0, 12 => 0xf0f00000000ff000000fc00ffff000000030c0c0000ccccc5c50000c5c5ff0000003000030300003333001100005555
  | 0, 13 => 0xff330000ff00333300003330fafa0000faeaf5f50000f0f0f0f00000ffff00000000f0f0fffe0000fffeffff00000f0f
  | 0, 14 => 0x30000003300000000fffc0f0c00000f0cfafa0000eaeaaaaa0000fafa00ff000000fa05050000555500000000ffcc
  | 0, 15 => 0xfffc0000fffccdcd0000cdcd040400000404ff000000ff03f0f00000f5f5eaea0000eaeaff330000ff33f3f300003333
  | 1, 0 => 0xfefe0000fefefac80000fac8ffff0000323200000000ccccfcfc0000fccc00000000cfcfff0f0000ff00ffcc0000ffc0
  | 1, 1 => 0xfafa00000a0a00ff000000fcffcf0000ffcffccc0000f0c0f0f00000c0c0f5f50000050500ff00000033f3000000f000
  | 1, 2 => 0x3333000000000f0f00000a0aaaaa0000aafaff000000ff05555500000505cccc0000cccffffa0000aaaaff000000fff0
  | 1, 3 => 0xc8c80000c8c8010100000101ffff00000505050500000000eaea0000fafafffc0000f0f0aaaa0000babaffcc0000ffcf
  | 1, 4 => 0xfcfc0000000005050000055530300000ffffffff0000c8c8ff040000ff04ff0f00000000fefe0000fecc454500004545
  | 1, 5 => 0xff3300000000ffff00000030030300000333fafa0000ffff00000000fafafffe0000cccc003300000000fffa00000000
  | 1, 6 => 0xffcc0000fac8010100000505fafa0000faaaff030000ff03000300000003f0300000f030cfcf00000f0f333300003232
  | 1, 7 => 0x505ffff0000ffccfffe0000ffccff330000f030051500000515ffcf0000000000cc000000c0ffcc0000ffc8
  | 1, 8 => 0x500005555003300000f3ffcfc0000f0f0ff300000ff300a0a0000fafa000000000033cccc0000ffffcc0c0000cc0c
  | 1, 9 => 0xf3000000f3050500001515000000003333fafa0000c8c8fefe0000aaaafffc0000ffccff050000ff05f4f40000f4f4
  | 1, 10 => 0xfff00000fff0ffc80000ffc8fafa0000fa00fffa0000ff00010100005555cccc0000ccc0fefe00000000f0f300000033
  | 1, 11 => 0xfff00000000000ffffc00000ffc0ffff0000fff0ffff0000c0c0ffff0000ff00ffff0000fefeffff0000fcfc
  | 1, 12 => 0xcccc00000c0cfffa0000fffacccf0000cccf000f0000000fcccc0000cc000000000000f00f0f00000f00323200003232
  | 1, 13 => 0xccc00000ccc0cccc0000fcfc0f0f00000c0cfff00000ff00ffff0000fffc000000000303fff000000000333000003330
  | 1, 14 => 0x500000005ffff0000ff0fffff00000303ffff0000000f00000000000ffffc0000fff0ffcc0000ff00c0c00000f0f0
  | 1, 15 => 0x3f0000003ffefe0000eeee00000000fcfcffff0000ffc0ffff0000cfcff0f00000fcfc333300003300ffff0000fffa
  | 2, 0 => 0xfff00000ffc0000000003030fffa0000ffaa030300000f0fffff00000c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x50040019405058000d40305800184030102e004050180a1640a8500c0140784c02004088180a124088400e004078180a0e40200c000d405018020c40302c080040501800094040180a0740301408034
  | 4, 0, 1 => 0xf818080040a81802274130180200400884000d4050184a004120180a07403084002340e0004618403088080340301402214030140e2040f8143c1840e8700200403010060040306c020340306808004
  | 4, 0, 2 => 0x88180a3341901802004030105400415810060040507000234050c00c0740a8180a3140507c0a1e4180440c07403014062f4050185c074168100600403004062c4158141c2a414818020040301000284
  | 4, 0, 3 => 0x88180e344
  | 5, 0, 0 => 0x5018620023281802172280141401001101aa06218008418505018820311a8180a012000d40c01000807ea3e088180a0151e81802031e2828023b14035414011d0a81aa1d03014720351c0440c010028283e06038d146e360080030a0a0301402355
  | 5, 0, 1 => 0x5018020325a8743e130080140c030012892a15030d8020050510c004206a8440c001408d402030012030a0a07818002351807c220600a8440c05008a1422100080c00a3e050185c0150503c0c0500a8f822060008d4141f030b802a470180046185
  | 5, 0, 2 => 0x781802000c28540c0122801422060080098a0a03004005350310402030c2818a4510014144806008007ea0a0313c0a235051380c0101a8543e060008d40c050f00c30a0a1807c0c01503038540024a8543e06028054560e0180092a0a03134004c5
  | 5, 0, 3 => 0x313c0a010c28740c03000bd40c052880c46a3e030048a3452c8186c0100287c260011861414060200c00a0a03014025850f84c0a010c2828a8060008d47a062b804aca0a03004683f50e8ac1c2a002818aa0101861414540301402a0a030042e005
  | 5, 0, 4 => 0xe8ac0a0e01a8740c050192940c012000c68a1f08818023452c818002811a8285601001754144f028041aa110301c00235031708a0011a9640c05008a140c050700c92a1103014020750501802002da828b405008a142a110300400a0a030d882075
  | 5, 0, 5 => 0x50dc060011a8040634068614101f0301402a0a0300406635050b4022a0028280c36218d1414060008cc2a0a03088502350518802001428280c0500985422060080cc0a0a2f818020050e8180a0e1528283e10038014141f0308846a0a03004bc035
  | 5, 0, 6 => 0x30040e001028280c053600d41c030003492a06029ac066a5050186c1200287c021e0006141469030140ea0a030040660534018060033a828cc0115001422062900046a6503004060052880c002306a8440c010011942811030047ea1d0300400645
  | 5, 0, 7 => 0x511c0252002818067311861414050080ce4a0601800467050e8181c0338a9640c01018ed414060017446a060280406705050182c00212828de01000fd4140602804baa0a03004006e50507c0c050928282806008fd4141f031b402a5900800500d5
  | 5, 0, 8 => 0x507c0c2711a87c0c05118614142d0180046a1d0301006005050b40a0101a8280c52001d5448060081c00a0a08004003f50507c0c7400a964c401000a141401001841aa0a11004500d50f8dc020038281800233206143a0e150001aa0a03004963f5
  | 5, 0, 9 => 0x507c0c4111a844f201000fd456032280046a0a0f8180273505004005d06a8ac0a010191543a06070007ea06028a0461850a8180203002828cc030008d43a063c00400a0a030040077503004005d0c28f814061388d40c0101800eca3d2d15c02035
  | 5, 0, 10 => 0x5018027e3ea8280c052b08d414790301446a1d02838060d5030140e030c28b40203000614147c0080c00a060b800461850f84420010028280c053d80d402033983430a0a03004e628505018027a1fa8280c360b001414051408c1aa1d0700c00485
  | 5, 0, 11 => 0xf81882010c28741e0607001414064181402a0a2707c0c0152c81802030028280c6c018d142a79008007ea0a400180023503004060041287c2601001c140c7a0188c30a0a0fa0400235052000c0500a8289c0f030054141f0300496a7f088180e005
  | 5, 0, 12 => 0x5019140101a8180a012b061414060d004e2a7903014021850080c00890c287c2206009e940006018005e8001408c1a1850522002001428280c874300550a060280406a0a0320c00235050ac060011a8ac0203002114147a0188c1aa05008a01a185
  | 5, 0, 13 => 0x50ac023a01a8280203002394141f0300476a0a030b8062350a87cf201002a3422060008d414064600400a110301406235009e8060d0c28280c1a0288d41414030040ea0a030d80a8b505014025606aa000c01000614f2060008c30a140881802075
  | 5, 0, 14 => 0x50680a0106a83c0c012280140c2e0080c30a0a3f8180033505018029200281834001186140c6b019ccd4a060705c004950f8440c0130281834050086140c040700c00a1103004003f5052440c0311a87d200100061414064780c46a0a0309ca4235
  | 5, 0, 15 => 0x30d802003828180a0101881414010180090a3d0f818ae015052340c003aa8280c01150d14141a0008c1aa1503004003f50300406930c28280c05019d54141f03004c0a0a1580406345050d9160006a9a03e060019d414470180046a650f81802005
  | 5, 1, 0 => 0x5018740311a9640c011d8a143e370080030a000301006004078440c0100287c0c00119c1414060287806a0a0f8400a235052500a0101a828b4050188d47a062b80450a1f030140270508818820101a8180600118814d006000a0cea0a17004060d5
  | 5, 1, 1 => 0xf81802003b29680a01018614141f0981402a0a0300406995052600c010029640c010025d448060180046a1d03038005d505018aa0101a8280c0501a59448060280406a0a07818020050a9fc0c010028280c360281d42601000fc30a0a0300406955
  | 5, 1, 2 => 0x30681c0024a87c0c050386153a060080d38a0600a6c0618505004740306a82934060380140c360380030a0a168042e0050501844011fa8745a0e01801414060281c8aa9a088180e005050189e0500a87c20001186142a1f0300400a0a0f84c00235
  | 5, 1, 3 => 0x50180a231fa8181c030012540c01000a104a0a1100c460d50528c02031a28283ea20008d4b21f0300400a0a032840a0150501802035028280c014fa7945601070a800a062880c002350308806230c28180a012880d41411030140ea0a3f81882075
  | 5, 1, 4 => 0x1f0194e0011a8f550060080d428110300c46a3e0329c0a0150501802035328f80c052288d43a800303800a850301402285050ac002811a8540c3100801414063a00c46a0a0f8043c0050300c00a511aa901406438054142b0280450a060080c002f5
  | 5, 1, 5 => 0x1580400280c28280c00119914142b009e806a060008c7e185050189e011a287c22060288d4147f0304800a1103004a400505018067311a8283e06009c5414060089c7ea0a0a0180623503014023f0c282954060280542a060080152a0a158042e005
  | 5, 1, 6 => 0x1f014024506a8280c0100175414060380166a0a00ac8003f50501882011fa828e8010183543a060d0141ca065880c00675050180a015828295e01000fd55c060080c00a061380c4618505018020056a84420030008d40cac0080d56a0a0300450715
  | 5, 1, 7 => 0x50b402030028280c170008d4141f03014eaa0a0080ce60d51f0288e0011a8283e470008d40c220700c92a0a030140217508818020019a8280c051880d422060281c06a0a1380c460d51f114002306a814062306861414065a80450a0a0fad002005
  | 5, 1, 8 => 0x50d80a4306a9640c010017540c010200c00aba0300c002350500400485ca8280c870281d414063c00046a0a5c0180a015052dc0c0500a82802001412140c360290c30a1f08818820150501802035b287c0c00118814141001800eaa1f0301402205
  | 5, 1, 9 => 0x51e0020006a8746e0101801414060080d76a110310c00235050042e0006a8440c050090d4481f0300046a0a0300c76235000280c16002018080300125414064580084a240f8180a015050188201142a0022060080140c010b80030a1d030e400285
  | 5, 1, 10 => 0x8818820103a8280c05018cd57c110300046a1d03038063451e818ae0311a83c0c010700147a0a0313c02a0a030040e2755f0440c0500a8280c874f88d40c01018ec30a0a5e8180a015340180a0333a8440c0500a7d46c430003430a0a5e01802005
  | 5, 1, 11 => 0x5701802001fa818a2001408d40c0500b0508a3701800461850300450340c28280c1a0008d46e050080c30a0a030680a0150f818a20011a8283ec00008d43e06008d030a0a0301c063450315c02035fa82802031d8354145a02804aca0a0fa4002005
  | 5, 1, 12 => 0x50191e0101a8280c011394940c0e000a092a0a08000463f505004503406a8280c0101a4d414060080d86a30088180203503004003f3828190e014f861422060080184a0660800468450511ca40011a87c0c0e0012551a110300400a0a0300540285
  | 5, 1, 13 => 0x50c00c0101a8f4ae01018354142b1500046a0a0301c00425050180a311fa8540c050080d414690321802a140f8440c2350521c029f06a8280c0101b1d4d0030019c1aa0a0300400c65050ac0a011528280cc5038014b4050080c8aa0a62004003f5
  | 5, 1, 14 => 0x53280c0011a8b406001186143e110800046a0a0332c06235053280c0500a9fc0c01001c14141f6481402a1103004240050504c02001fa828281f0308d43a2b0700050a0a030140e3f50501990031a28540c030008d414060095868a0a3c81802345
  | 5, 1, 15 => 0xf81802730c29640c030008d4147f030140ea0a0fb10020050300c00234128440c36038014b2060280406a3d0313cae01503114002366a8283e1002805414790008c7ea2b008a80018503014024566aab83e060080141479028047ea0a0321d98015
  | 5, 2, 0 => 0x52605a010028280c014d80d422060080c68a0a158040044503004e6280c28743e0602839414060d00468a0a03014542350507c0c0518a82856011d0a9414060d08846a0a15814062350f8440c0503a8180200141c140011030140e811030150c015
  | 5, 2, 1 => 0x1581402030c2828cc01000a1414030008d9ea0a330d8860050501802036728187203001254141f031e846a0a030140e285050b4020014287c2001000614140602948a0a0a03088062350507c20003aa9e402001f86143a060283850a0a0f8b402005
  | 5, 2, 2 => 0x5018da0101a8280c010b00141405008a81aa590080c000d5030a800230c28280c03119c54141f3c80046a2b0180046185040180a0101a828022a0012140c05008a830a1d030382e0055d07c0c0011a8280cd0008014fe060380030a01228001acd5
  | 5, 2, 3 => 0x5018004411a8741c00140354fe240301c00a0a0f81802bb50881800231fa8280c3b1408d40c520014030a0a030e8542350f818027a0c28280cb50188d42206028047ea0a15000460d50e818722a0028280c050900d4141f6480468a68031ac06005
  | 5, 2, 4 => 0x5004067106a82856362180142a06028047ea0a0300406d351b80406003828288e050188d414066900046a38030048a005050180a43212828a4002803540006008840082d0700c004952c98802030028180203388614145a0080c68a3e033440a015
  | 5, 2, 5 => 0xc011d8a030a3d03354020350507c0c0519a82806001192147ad40300406a3d03344020350a81800231fa804540006861414061b00066a0a0280406485
  | 6, 0, 0 => 0x340280c0e0180187c0a03000465060002828060080d43e11030d8020060507c0c001194180c050080c8a186000280a0311835414012900c000d6053580c050080d814ca030680200605018023b1413187a0a0301406236050d8060011835814060700050236050ac02031500183a110300406006
  | 6, 0, 1 => 0x881802030008d8147f0f818002360f81802001f8619b01d03038060060001802001f8614001f088180a015050180a0101afd80c0322800461860504c0c050080d8140602804069c60501834010008d8147f0f8180a016050503e060080d8000a030040673505151ae0600801814061b00516006
  | 6, 0, 2 => 0x1b00406000686187c0a0f8180a016053280c0101801800060089c061850500c8a00118359b20a0301402036080180600118618700a0f81802006050440c01000fd814050080c8a0d60e9a00c030008d8140601800468460501802004b93183a0a15804540060007c22060008d414130300c00236
  | 6, 0, 3 => 0x50180a0101925800030008c1a185051bc0c01000a19b60a0080c000d61f0280c05008a19b40a03014062360507c0c05008a18000a0089c060d5000f80245000354141f08004060060500400284b835800050080c1a1851f0283e060008d8000a030d80a4351e8180a01018618001d030681c005
  | 6, 0, 4 => 0x6d0280c016900183a1f0303806006000280c010b80143a060080c00de6053740c050080d81406018a80023605018060011925814060280c862363f87c0c01000618147f0301c060061e8280a010183587c0a03000502360507c0c001408d9b80a03005a40060a8280c01000fd8140107000500d6
  | 6, 0, 5 => 0xe82856030008d9b406028040618605018027e018d18141f03004004c6050180a034f88d83a0a03014022a6050180243000fd87c1f0300400186050400c01000a183a0a15814020360007c0c0100081414a20300c0023605004060006a11814dd0300c00236050180203001d5814690301402036
  | 6, 0, 6 => 0x300c860011861814061c80c002360300406000c1258fe240f818020060301402032186181406028047203605018021e018018141f08004002366d01806001186183e0600800501860e8280c2a0008d814060280406e060501802030037d800061b10c0018503004a45101801814060094800426
  | 6, 0, 7 => 0x280c01018ed42a0a0f818020060501802031a2718d00a0f8180023605004060006925814061b0040e0060f81802000c1c1814050080c860d66e81802030006187c0a00800500d6050180a031199d814060180046e160e8280c220080d81406008007e4660e8180203001a98000a1b10c000d5
  | 6, 0, 8 => 0xe818022a000618141f0301c002360f8440c01218018d00a03000502360e8ac020300061800110300486005051fc0c012180180c050080d3e1865f0280c01000fd8141f030140207605004062a00035814060295c062360500c860011835814d70800c0023605018020300389800240f81802005
  | 6, 0, 9 => 0x280c01140d15b40a030d8860060e828022a00035814100080c00e460501802072280181406438140623605018a40011941814050080d3e0d65f0f80c01228018140601b8c00236000283e06008d14140617014020360501844010188d9b80a0300400286088180203000fd8148d0300c00236
  | 6, 0, 10 => 0xa8180203000fd9b00a0300406006052d00c010180180c052b804061860501802031a0618001d030881c035050186c012900180203218001a186000280c8700a7d4b20600800504c60300c00230c1a9800680300c006750300c00233386183a0a03004742a60e8280c050188d80c050080c306a6
  | 6, 0, 11 => 0xe8280c01000fd81411030040e0060507c0c520008d8140600b94060063f8440c01018018141f03004004660e8280c0169001814030008cce0d60501802001437983e060081c001865f07c220600801800be08818020055f028fe06008018003d0315c0203505018a2030008d83a0a0300400446
  | 6, 0, 12 => 0xe8280c011380d83a3e030048a0060e82802030012183a0602804061860e87c0c012280181406009488a006000dc0203000614141f030680200605018a4001408d8000a03068020050321c0a0101861814470300c002362c8280c01000a18140602b3002036050181c0300125814052b804060d6
  | 6, 0, 13 => 0x80c000d0c1a9814060080050e86050180200141a9814661b004060060e8280a01018358140f03004060066d8280c36008018140601b9c002360301402030c2ad8141f03004006a6050180200118fd814e603004063465f0280c01000a18148702804060d60e8180600118618000600b0400845
  | 6, 0, 14 => 0xe8281e0600801814062781402036050184401019c582a1f03004060060501806002508d8140627814ae016000540c0101801414d703004540060e87c2206008018140602804064a600028560115001414060089c062361f01802450008d800140f8440c0150301402031186183a0a01800460d6
  | 6, 0, 15 => 0x28f201000fd41406628140203605018020339861814060080c00ea6053283e06008018000a65018020050e80406000686183a0a030d886006000280ccb0080d414060080c00706050185cc50080d83e110300400236053a40c030008d814e9030140203600028281f03005414050080c460d6
  | 6, 1, 0 => 0x2856050080d402030008c1a186050186c430008d800590300406005050ac6c010180181406018004642605018020e019c583a0a030141c036758280c01018018000a0f84002005050186c050090d814066280c00236050180a010190983a060d0041c0060507cf201000fd800060091400cd5
  | 6, 1, 1 => 0x507c0c001186183e06008003084605018620101801814ec0301402036052400c01018018000a1580c0023505245ae060080d822060081c06006053740c36008018147f0f8180e006000280c05008a94141f03014021866d0740c01000a18000a030684401500028fe060380153a0a0301402036
  | 6, 1, 2 => 0x740c0e000a1414063580c00236050180028118618141f0300400756050180a6b0080d814690f8180a016050186c0500a7d8140602838062360501806c00008d814060280450186053b00c030008d8140600bb806006000743e0607001414060180046ed6000280c2a0008d4d00a0300406006
  | 6, 1, 3 => 0x5018020e000fd814060280c465060507c0c01003358000a0314800505030d8024300061814060080de00060501802170012583a060700c004961e8280c050095980c010180084186000283e06009e94141f03088020360501802031a1f5814065880c002360501806ef0008d80cc50080c00186
  | 6, 1, 4 => 0x5019a2050080d8000a008a8000d5050186c030008d80c0e01800461866c0f80c012280180c050083806186053980c05008a1814360090c000d600018022a000614140101800840d6050180a01143818000a0300406715000ac020300061414f203004060060531402030003583af10300406006
  | 6, 1, 5 => 0x53240c050080d814060080c005d6000440c01000fd4000a0300476285051fc0c01000fd80c01019cc306a61f0280c050188d8141f0301406236050180ad50080d87a06028040645605014020e018358000a032d4020350501802520180187a0a7301802036053500c050080d814060080c00f36
  | 6, 1, 6 => 0x50400c050080d87c0a03004003f6000280c43001095ec0a0300c00236050180a01018f19b80a03004540061235c0c0101801934110300406006050180a031408d80c030008ca01867a8280c01018019e80a03004060060f8440c01000fd8140e01800460d6052343e060008d81401000a01a186
  | 6, 1, 7 => 0xf8180a0101861814c403004060060002802030012142a1f03004003f60535c0c01018d19b00a0f818020066d0280c011500183a06110041c036000540c01000fd53a0a0300406346052680c01018018d0060080c00676050180a0101bdd814030008ca00d6000288e030008d43a0a03004005d6
  | 6, 1, 8 => 0x3004064500125814110300c002360301402031406180cac02804061860501806002608d87c0601800461866c0280c01000a18fe1f0881802006050180203000cd83e060180046186050440c050080d9b00a030d886006050180a0101931814062680406006050ac02032180187c060280406186
  | 6, 1, 9 => 0x507c0c01458019b4db03004060060e828cc0101801848061b004060060e9a00c01018018003e08818020050501402031403587c0a3f818020060507c0c410080d8000a03104020351f02806001183583a0a1680406006050b40c01018018001d030e4060050300c00281186187c0a02804060d6
  | 6, 1, 10 => 0x6e0280c030008d83a2b0080c8a0060f8440c01000a1814060080050f96000440c01000a15b43d03014020366e0280c050080d8141f0781802006051fc0c01000a18147f030d886006000281e06008015f00a03014020360500c002811835820060080c00186340280c050188d87c1f0881802006
  | 6, 1, 11 => 0x80c002806861814060081c003f67e0280c0101801814064180406006053240c01018d18140101800980d60501802030012587c01018001a1861e828b4050080d8000a0313c0a015000543e06008014140618804003f67d8280c030008d80cfa0080c0018603004060026061814061b00406346
  | 6, 1, 12 => 0x6d0180203001258d00a01800460d6050180a520188d8001f09804001850507c0c05008d1814060180046de66e0180203000618000a2a018020050507c0c01001c18140643814024360e8290006008018d0060180046186050180203228d1814060280406de60501802001faa580c032280046676
  | 6, 1, 13 => 0x501882010380d8147f030040e0060501834030008d87a060295c020361e8280c01018d197c0a0300c00236050190e0500a7d83a0602804064560501834050080d97c0a03014020360300406000c3f5800062880c00235758283e0600801800060080c68185050180a01140d1814060080c00b36
  | 6, 1, 14 => 0x50180600119a983a1f030041c006340283e060080181406008a8002360507c0c3100801800590300400285050180a01019a98142b0080c002360e8194e0101801800060700c004950f8440c01038018000a0080c680d5050180a010199d81406000a046426000440c010380143a060191400236
  | 6, 1, 15 => 0x740c0e15001414060081c00286050180252001418001d1583806005050180203003098001d0300c004a5000283e061100540c520180046186052340c010180183a0600838002860535c0c001408d8d00a03004002861f0186ca7008019b41d03004540060535c0c05008a1814d70800406006
  | 6, 2, 0 => 0x5068020300035814d703004f40360e8280c030008d80cc101800461860e818020300211814060080050e460e84c0c0101801814067f088020366d0280c01018d180c0500b0406186051480600118359b4060180046676000280c01001854000a03088022855f01802030006183ad70303806006
  | 6, 2, 1 => 0x50180212018018000a0f8180a2350507c0c0129001814061b01402286050040600069a9800063580c006a51f0280c360008d9b00a33004060060507c0c360008d814060080c00ff66b81802001406187c0a030d80a0160e8040645000358141f030d80a016050180a0101aad814060080c86346
  | 6, 2, 2 => 0x1f0280c05009158140600800505d60507c0c0500915800060080ce61854d07c2206008018141f0800c002360501802034f8d19b41d0300c00236000280c051408d4140600948002860f8180203001c1814061b00050236000180203001c15b41d0301402036800280c030008d8000a03004005d5
  | 6, 2, 3 => 0x1f0186c01000618149a0f818020060f8186c0100061814061b01c060060511c02030008d80c030008c30846050180243001098001d030141c0350981806001186187c0a0311400236050180a03118618141f03114002360301402030c21183a060080c001860e8186c0e01801826060280406186
  | 6, 2, 4 => 0x507c0c01000cd8141003000502360507c2206028058001f0300046185030d802001406183a0a03004740366d8283e06008018003e05018022750507c0c050380d814060180046756000283e060089d4001f0301402185000280c050380d4000a1680406005050180a860080d814061b004004c6
  | 6, 2, 5 => 0x6c0285601018018140602804504c600018002811861414060180046cd6050189a01000a180c522880c002360507c22060008d814c40300400286000280c7a0188d47c0a1b004000d61e8283e0602805800060280450185050180a0101b35814062b804063461f028cc010180181406008007e186
  | 6, 2, 6 => 0x6e3a40c0101801814050080c1a1860e8180a570080d83a0a030040634600028002811835414064380406346000280a01140354000a0f818820150300c00230c12581406000a0982361e8280c05008a1814e603014062366c0280c01150018143600800500d60e8180239018018002b0080c8a005
  | 6, 2, 7 => 0x300406000c37d814060080c004260002900060080143a060080dc60060501834050083980006009e80618500028f2060008d4001d0700c000d50535c0c1a00801814030008c1a1860080c000d0c2118000a030140256500028f20602805415020308802036050180203004059b0065380406006
  | 6, 2, 8 => 0x507c0c430008d87c0a15804060060000400280686141401018001acd6050180a0101a5d8140602804063f6000280c83008015b40a03014022860507c0c01001258000a009e8060d50507c0c050090d80c01000a0981861e8180a010700d80c010f00c00186730180a0101861814060d03800236
  | 6, 2, 9 => 0x507c0c0500a7d814060080c010360501802b101801814060080c764c6001e40c01000615b00a0300c00236050186c520008d814060700c00236050ac0203000a19b00a0301402036050040028260358140600800504960501806004b88d8140601800463f66d0280c001408d9b81d0303806006
  | 6, 2, 10 => 0xf8180243000618000a0306800235051fc0c050080d8000a030d9160056d0280c013d00d83a0a1580400286053c40c050080d822061b004060065f0283e0602805814063580c00496000280c1a0280540c012880c00236050186c1a008018141f0300400b365f0280c3600801814060080ce66a6
  | 6, 2, 11 => 0x50180239000a1814064580c002360f8440c030008d8000a030b802035000440c030008d40c010700c00496051fc0c030008d8140602805160360300406001f86183e11030140203605018a4450008d8141f0310402076053c40c030008d9b40600800501865f0283e060008d800110301402035
  | 6, 2, 12 => 0x1834010006143a060083854006340280c030019d83a2b00838060060501958050080d8141f0300400c266c02802030003583a060080c004a6050180a57008a18148d0f818020060501800281199d8000a48818020350507c0c052b8059b0060080c001860507c0c001199d8700a0300406006
  | 6, 2, 13 => 0x535c0c220080d814810300c00236054100c010180183a0a0f818002360f81802000c1a98140643814022860500406002803581406658d8020360eba40c010180183a0a0f8180a0167b0280c01018018fe060080c001861e8280c570080d87c0a0321c0a0165f07c0c01000618141f0321c0a016
  | 6, 2, 14 => 0x507c0c01090018000a2d014020350507c0c050088d83e060080c0020605018020e018d180c6b0080c006a605005160300035800060080c0020505018440e0188d87a0a0321c020360e8280c001408d80c01000a0306a60303806001199d83a0a0301402286050180217018018000a0d004000d5
  | 6, 2, 15 => 0x340280c030008d8000a030d80e0050300406000c1c183a0a03004f40360e8180a010700d83aec03004060060535c0c050188d8d00a03014020360e87c0c010006180c3600800308463f8900c01018018140602804502360e8280c010b8018000a0f840002350300c004a118618001f0300400705
  | 6, 3, 0 => 0x50180e030008d8000a0f84c02005050186c01003359480a03014020360507c0c00119d58000a0f8180a075050180a010380d8141f030150c016050186c220080d8481f03004060060301402031a0618002403004060050e8181c030008d83a0600800501860507c0c360380182a0a0300406006
  | 6, 3, 1 => 0x1f35c0c01228019ae0602804061862c8180203001318142d0080c0049603004002811861814060080c00fd61f0280c01018d18141f030040634605018027a0188d814050080c680d6050180a0101b9183a0a00800500d6000280c220188d5f60a03004060060535c0c016900183e060080046186
  | 6, 3, 2 => 0x31ac0600118618140602804a40362c8280c01018018140602804069e6050186c050188d80c05358040618605018b8030008d80c017700c00186050040028118359ae06018004618634018020300061814060080c503464801802030006183a0a3c8180200634018020300125814d7030044e036
  | 6, 3, 3 => 0x1f0280c010010980c0101801c81860507c0c010010980c0101bc0001860001802510180147c0a0331402006052a00c050080d814062900c002360507c0cc5008018147903004002360e8041c0300035800061100406185050180203001198d00a0080c000d6030040e030006197c110300406006
  | 6, 3, 4 => 0x507c0c00118fd814065380c00236030d80a0101861814060080c00e86000280c00118fd414066080c002360507c0c05008fd814065381402036000280c05008fd414060280582036050180a032288d814060080050426051fc0c0177801814061b10c0042600028440101835414061b004003f6
  | 6, 3, 5 => 0x3004a40300061814ec0300400286050ac02030012583a0a03068020066d8280c050080d8141f0303800236000f80c0500915414060280450976030d8060011861814d7030d8860063401806001199d8140602804fc036000285601000a1414100301406236000280c740080d4141f03014020e6
  | 6, 3, 6 => 0x3e0329c020056d8280c030008d8143602804060d6050180245000fd8281f088180203605018022a001258000a0309c06235000f80c450008d41406000a12e2360005022060080d46e060080c00186050180a01070a1800060280c46185
  | 7, 0, 0 => 0x50186c010180030e006d0740c010180180000050180a011428f814060080c002370507c0c010180046e00000283e060008d4000a030d80200143000000a0f8180a0150e8280c010180050e001f0280c36008018000a0f8186c010030747c0a03004060070e8283e060080c00e0003005820300061814060080c0023283829ae060080c00187
  | 7, 0, 1 => 0x280c01000a098c00053980c050080d800000300400280c280014060080c00cd6000283e110300400c00000280c013d00d400000f81802000c2800001d0303806005000280c030008c30c000300406000c211800130300406000c30007c0a030048a006000280c050080c30c000507c0c0122801814060080c002811b800000a0300050235
  | 7, 0, 2 => 0x14060d00400a0a6bba40c0101801c140600948060011bb607c0a03004060070036014060080c00c0a0f818020e01801c141f0300406001fb80014060080c00976000280c01018007ec006d0280c01000a18000a0f818024300300014060d0041c0060000014790300400a00050040600068618d00a03004060011b800000a00800500d5
  | 7, 0, 3 => 0xe8280c010180092e0a030d8020300109c000a0301402031a30001406110041c0360007414060080050c000e8283e0600801814d70300406ef0038280c0101800306a71f0283e060080c00e0005018028b018018001f088180203003028fe1f03004060070000022060080c00a00051fc0c01018018000a7881802030030017c0a0f81802006
  | 7, 0, 4 => 0x35c0c010180030c00050180203003918000005018440101a829ae060080c8a0070507c0c010380c00e00050180207018018001d030041c0300300014d70300c00236001a014060080c00c0a03004060011861c000a6b8180a0101b029ae061b00406007000280c01000a046c1d05018020315001c3a0a0300406000c3800141f0300400236
  | 7, 0, 5 => 0xc050080c30a00050400c030008d8000a0f818020e0030000c360080c00186000283e06008007ec00050194e0101801800000501802001fa800140600b0406006000280c032280046cdc0535c0c0101801c000a03014020322b000000a0301406235000280c012900c00c00050186c030008d800063580406000c300014061b01402036
  | 7, 0, 6 => 0x280203228001ac000007c2206008014000a098180203003000147f0f818020060001802032280030c00000280600118354000005014020306a8007a0a0301402036000286c01018001ac0a6b818020321801c000a030041c00143000000601800461850036c14060080c00c00000280c011380d400001f018024500280014060080050976
  | 7, 0, 7 => 0x741406008a800c000e8285601018018000a0301402034fb00014dd03004060060507c0c010180030e000501806430008d8000a03004060024b00014060280406436000f814060080050c006d0280c030008d8000a0f81802001430000001018001a1850000014061b10c00a006d0280c050080d8003e0507c0c0100336814061b00406007
  | 7, 0, 8 => 0x6d0280c010190c00e000e8280c030008d800060080c00183530003a0a03014020360e8280c360080c00e00050190e050080d9b8da050180203003800141f030040e006000280c052b80406c00050040643000358000a0300c002333b029ae060080c002370001802032180030c0005018023901801800da0300406000c307414d70300406007
  | 7, 0, 9 => 0xe8280c010190c00eda0e8280c0101801c000a7481802030033703a0a03004060070002802030008c1ac0a6b818020e01801c000a0300406002530000c010180046186000741401018001ac0a0801802030008dd7cda0501802030038280c010191400237000740c010180030c00050180a010188d83a0a0300406450038280c360080c00237
  | 7, 0, 10 => 0x280c0e0180046c00050180200140618000a03014020e01b00014ec03004060061f029ae060080c00ed8050186c0101801c14060080c860011b800000a0300454005000283e060080030c0a030d8020e01801db40a03004060011b8003a0a0303806006000280c360090c00c00050180203001098147f6b818020300380014066280406006
  | 7, 0, 11 => 0xe8280c010180046e000501806001408d8000a0301402031430007c0a0300c00236000283e060180046c00050041c03000358003e050180a0101b000141f03014020361f0280c360080c00e0a0f8186c0101801c14060080c002333b8000c010700c00186000280c030008ca0c0a3f8186c0101801c14d703004060014380014063580406006
  | 7, 0, 12 => 0x280c0101801bccda050180203000a1db43e050180203003800000a03004063450037014060080c00c00340280c030008d8000a0080c002806b0007c0a0080c000d6000180203000a030c0a0f8440c0101801c000a08818020300300014060080c004c6000f80c010180030c000f818020300061814d703004060072380014100300406006
  | 7, 0, 13 => 0x14d7030040028605018020e0180046e00050180203001a98000a03004060033b2f87c0a03004060075f0283e060080c00e0a030d94e0101801c001d03004064500300014060d004060066c07414060080c00e005f0280c010180183a0a030041c0300380014062900c00236
  | 8, 0, 0 => 0x28020300035400060080c00185050180203228018000a0300c00235000280c050080d414061b004060060535c0c0101801814060080c00186000280c01000a14000a0f81802005050180203000a187c0a03004060060507c0c01018018140600838060060501802030008d83a0a0300406006
  | 8, 0, 1 => 0x50180203218019b40a0300406006
  | 9, 0, 0 => 0xa0300406005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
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
  | 0, 0 => 0xc003007847e002bd6dfee1e96e15cc2e30e785240203d00fc55436d95
  | 0, 1 => 0xfca4b0407a018003dc0fff3915614cf6f70efffa5823cfbf3fdffe9608
  | 0, 2 => 0xcc2f70e9e48f807ffd2fd7fd7ff9df08fcfb87a01803f292c11e17f81d
  | 0, 3 => 0xfcaff0e0000078bffd2fd5e15f81caf5030067b718703d40fc600169f7
  | 0, 4 => 0xee3f7cefe525fac3040c03ffc9608f0bfc0ed7adbe573095fd606b69f7
  | 0, 5 => 0xf0b48f577bfbfffc23f02aa15f9fff08480066121823ff92fd467a39e3
  | 0, 6 => 0xf08fc0a67b71ff842073c6a149008f3ffcfffff25fa83d40fc7fffffff
  | 0, 7 => 0x3500f1ffff5873ffffffea15f9ffab5b6fbf71fbe743d00c01ffe9608
  | 0, 8 => 0xf0afc0e01a0078b3090c1067b79f70c003001848e006b86df2bb949608
  | 0, 9 => 0xef7e30e7f5ffe74ff42fc406801e2ab5b6fbf85fe7fc002d02a1ee07ea
  | 0, 10 => 0xaf5030066171872a86dbefffdd61c03500f17e5ff877f2d2c11805c01c
  | 0, 11 => 0xf3dfcf16e525820cf423c5f97d61c03500fbf847e003ffd2fd5985c61c
  | 0, 12 => 0xf0b480478474003ffd2c13805c01c5ca4b0478424000c2473c60280062
  | 0, 13 => 0xf3dfc0019e8e78abd6df2abfc97ea0f4b7fb8000078bfffffffffffe1d
  | 0, 14 => 0x100f18005a7dbc2bf0395eb6f95aa1b6fb87b81ffd42920d40016814
  | 0, 15 => 0xffeffff6e5758710090011e11f8010f403f1570dbe57cf7f3c67fa3fe3
  | 1, 0 => 0xef7f7ffd605b853ffd7fd60014014cf6e30e0005a057c2ff011f95fe08
  | 1, 1 => 0xaf5b70a87b81ffbf2ffc3b98486080f403002ff258203dc0fd66101000
  | 1, 2 => 0x33d0800785fe076a86dbefe11f80055e490466171877ff7ff2be11f9e2
  | 1, 3 => 0x8c0a30a08404003ffd2c10a149008ae1b7fbfff25faaa86dbeff95fe1d
  | 1, 4 => 0xcf64304285241a80d2d3effffd61cf0afc04785a4023bdfdc38a949208
  | 1, 5 => 0xf3d48007ffa5fa8c2473c75eb6ff7000b4fbffff58700d40001ffa9600
  | 1, 6 => 0xfcaff0e08404002bd6df2be13f801001000081a0078bf2ffc3a67a39e3
  | 1, 7 => 0x7ffff873ffffc39e7a91e251e48357e5a58203080c11f95fe1c
  | 1, 8 => 0x2003501ada7df3d90fd5e79f9e2a01b4fb8000078f30bdfff805c01c
  | 1, 9 => 0xf503f1a85241a800053c75eb4614ef7f7cefff7f873c2bf0109ec87ea
  | 1, 10 => 0xffcfff17e47f852bd6dc01ffbfe00108083166171823bdd0c101ea07e3
  | 1, 11 => 0xb4f1000007dff23fc01fffffeafff4b047ffff823ffffffffffd7fe
  | 1, 12 => 0xcc2e30e7fefffdf30f8c3a006001dcc2e3040000078bc2ff01046a29e3
  | 1, 13 => 0xcc0e30066171ffbc2fa039ff9fe00fffffff0000a007ff12c0067839e2
  | 1, 14 => 0x200047ffff877ffd7c13ffe961d000000afff7ffabf2bfc1018007e2
  | 1, 15 => 0x3700fff7bfbe7400283edffffe08fffff0e87a51fd8cf47001fffffff
  | 2, 0 => 0x1ff9fe0000000f17feffe54c26f02bfffd61c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff093f87f87e503fc24fe1fe0d80fcc0e35e7f849fc3fc24fe15412590
  | 0, 1 => 0xff093f87f80000003c0d7f99f1eb3ff0ef5ffff80000001b019fe00000
  | 0, 2 => 0xcc0ef5fe67c7acfffc0007fe12590ff0ffffff849fc3fc00001ffff94f
  | 0, 3 => 0xff0fffe7f849fc3ffe4fe1fe1fffcff06c07ff871af003c0006001ffff
  | 0, 4 => 0xee092c87f80000fffe4fe7fe0000000f6c07ff849643300728601fffff
  | 0, 5 => 0xf93f87f849fc3fc3f29e01f27f0ff090a066041ac3fc0000067e3943
  | 0, 6 => 0xff0fffe7f879ff003c728601ed80f00f6c07ff808503ffe4fe7fe127f0
  | 0, 7 => 0xf0001ffff1af3ffe4fe001fffffbb092e877049ec3fc24281fff27f0
  | 0, 8 => 0xff0fca600000003300000067ef94fcc083580078600ffc24fe199e0000
  | 0, 9 => 0xff0e35e7f849fc3ffe4fe06602140aa092c8007ffffc001b01e01e06b0
  | 0, 10 => 0xff0000066041ac3fc24fe1fe1c6bc00f0000667f7aff33c0000000c00c
  | 0, 11 => 0xffffca0667b603ccfc428199fc6bc00f0007ff848503ffc4281981debf
  | 0, 12 => 0xf00007f878503ffc0006001c6bcccfef5fff80850003c728601eda6f
  | 0, 13 => 0xffffca019f8e503fc24fe1fff27f0ff0ffff80049fc3fc3fff9ffed80f
  | 0, 14 => 0xf00018007fff0001b019fe127b0aa093f800781ac003db4de001fffc
  | 0, 15 => 0xff0fffe667f7afc0018019fe1f943ff0fffff7049ec3ffff287ffe3943
  | 1, 0 => 0xff0f3fe7f849fc3ffc4280001c6bcff0f3fe00077affffff281fe1fff0
  | 1, 1 => 0xff0000000781af3ffffffffe127f0ff083587ffb603c03c0007fe12140
  | 1, 2 => 0x33f000000780002a824f61fe1f94f55f6c07e6071afffc24b21fe1fff0
  | 1, 3 => 0xcc083580078600fffdb01e01e0000ee093f87f849fc2a824ba1fe1ffff
  | 1, 4 => 0xff00000007b68bccc3fffffff06b0ff0fca67ff80003fc3cff889eda2f
  | 1, 5 => 0xfff00007ff8000003c3007fe1ffff00093f87f871af003c0001fe00000
  | 1, 6 => 0xff093f8007b603ffc24ba1ffff94300f0001ff84850333db01e67e2140
  | 1, 7 => 0x6c07fffffff3fc3fff9fff214000f6c07fff800000000d61fe1fff0
  | 1, 8 => 0xf6d37807b603ffc24fe1fe1f94000093f80000000f303ffff981c00c
  | 1, 9 => 0xf0359807b613c0007287fe106b0ff092c87f87fff3ffff29ffe1e7fc
  | 1, 10 => 0xff0fff87f87ffc3fc24281fe1f94000f6d37e6071ac3fc00001ffe0003
  | 1, 11 => 0xfff800001afffc3ffe1ffffff0fff83587fffe503fffcff9fffe7fc
  | 1, 12 => 0xcc060067f87ffc333f8d7e01e000fcc0e00000001ac003db0006602140
  | 1, 13 => 0xcc0e35866079ff003d8019fe1f940ffffffe0000600ffc000006603940
  | 1, 14 => 0xf0007ffffe53fffc3007ffe000f0000007ff87ffc3fc3f28198127f0
  | 1, 15 => 0xf0007ff879ef0003cff9ffffff0fffef5fff879ff0cfc7281ffffff0
  | 2, 0 => 0x1fe1fff000010a07f87f74003db01fffec00c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 261 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 261 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 261 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 261 then wireAt i else 0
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
  | 4 => 28
  | 5 => 1024
  | 6 => 1862
  | 7 => 430
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6671fcef2de1b88e0312870dfc13ab4d17b674ed07caa7dcbf2de12cbadf507ca897926c3926793a84d260c90bf565b8d8579f289d1932a82672f1a7e78c3d37d8416487867b5397511f3496a160e31503827223bbb4a7b3584f0773233cac93117741625d675151a709d0e0c9a3f0f
  | 5, 0 => 0xff42a9a0f7c45810f49110e0f0e50530e6e61120e0548910d8b21800d7c2e290d245d2d0d23b8f40d1520d30d02a8730cef75130ca5050e0c95a1050c7f22610c4fb3330c2abad20c0f34a50bedfa1b0b483dee0b2d37360acb6c280ab23f7c0a85c51a0a42ead70a4251c009bc30d209829e6b09605451092c718508e2b75e0864cbe6084b91cd07c1ec3c07aedd510752133e0717a7ec06e22582064f949605fe0fbf05b855ee058530590515429d04ed04bb04a4bc2a04a30e6a04884e86047dcff4045067c30430a1210407bc5e03c3dc72034392d5032098e402c6d7480245afa5022737d001d8d1b301bc6948012f60a301154d8a00ae4c5f00481806
  | 5, 1 => 0x20029af31fc22fc11fbc74371f6214021e908a4e1e8492181e3f81531e1f9d301e17ac541db4d3081cd5bd921ca852df1c8192ee1c50a1dd1bcf1aa91b4b4d311b4295471b05a4ea1b03a2cb1ada5ea71a720e0c1a3d97ed1a3c7ed019fcdcbd19893b27197d66ba195782f5193edb1c193c845e18a11f0b187d2c39185046f217df380d17729023176772e7175ea13b1732ee101702a26716c300541682770c16679cdd16452bf116403669153990c91536a221152bc12614fc8c9114d93cbe14ca51e014a4bb9513e422da13c8551e137fdc2e136d2e2013159bae12c9984d129dc248129036081212cb5611f39aff11c2b028112b8c6a10a09285103409ef
  | 5, 2 => 0x2f0602762efbd6952eec7f062ed53dfa2eb85db72e8be8d92e5c9fe42df7f63c2de65e3e2de406262de2532f2dbe131f2d60f4692d2f73e82ceb7ad22ce7d13d2ca4a0512c358ff02b8620702b1b25202ad4399f2a5de6e129bc415c2985d46b297918f72914dd6a28d739ea289103fc2837be2a2801989927fc3dfc27bac21a27b8f18627a68432270eeccc26adfc5e25da528c25b6c9ac257c63f72540fb6324f1639c24c9b7252485ece42471e6292453248823f87c5b23f2a6cb23a8722c23888e9f237488a122e1e22b21ffc87821f4ab3c21dc96fc218fdabc2176ef00215843ac21579529213eb13d211881bc20c7289f20b9460820a2ba6b2060ac0c
  | 5, 3 => 0x3e87fe9e3e2800103e14f8923df3dec13dbcab403d08fb253c9179e53c50e4ce3c45c7923c449c073c193d023be0f7123bdd508b3bc697f23b76a4603b6fa0b03b576e793b1eb95d3a990c353a6b5dab3a3ec1b33a27f30d39a9d945392e898c38a609c438123b9637ff9bd037349e53369a4d12362a5f5635da0790357850bc3573d26a355bd418352b095835174eba350f01ea34fa4d6934d1b74734c0bed334ad38c034895f303437869434024d1d33dec90b33ac74773392342f336ed41332f358c032e4ba2f32b5644832b24755327b532a324bcc6b31dd72513187f8fb31735c5730f3174e3072980e301734972fa073b72f8af6042f403fdc2f3fffde
  | 5, 4 => 0x4ce1e9df4cd37ce94cd368164cb866b34c94b2014c1b788b4bf34fa74bc732324b6261b24b3a49b34b1d9fb54b0cf4534b0685314afefbca4af84d174a91dbf44a1488c0493f7556493b4ceb48a7bedd485dff1f48383e5747f04f4447c71e4d47b4dabc473f7cd7470b121b46daac5746d80a5546c6408446bf0f8d46853ef84683204b467f48e046681c994665a96a46452d3046236c5f4615344545fa3b6845b21eb64539143f450c78b64458eb4c4447e29e43c4e03a43978831434b628f424f490e41ec13f7417df3f14172d6b5413b0d764120eee1410e063540ea047b406d4c494052b9823fe2c8783fd135f13f6bed2a3f60bd113f3d2adf3f1ad37b
  | 5, 5 => 0x5b1e74175af93d455ab8edb05a81a5405a610cdb5a579cdc59d2583e59d1f20959ba30df59847b0b59768e92597330a25954b59758f249ed588fe81757baf8475787d2b2573dc28a5733abe6573311e45725670857063b5156c765a2565e0ced56485ad6563a6cc55619121d5618248555b89d84558a77c2557df4095566c901552673395507063354c631a054b9e0b354a5491b5412393c52ea6df0527ae9fc527913f6523308c9521cc34a5210e027515d792f514f48c1513d1cba500522014fd9f7104f6a44664f40782f4f3eb0d14f3095404f0d7a0f4ed0af5c4e9c3e1b4e383f1c4e341c414e16afdd4ddf363c4da6c2214d95fb244d91987c4d072c98
  | 5, 6 => 0x6e6e5e576de8f7b56dcd496e6db6a3216d4ba3356ce020e06c3ac7186b9c58636b6f1a7c6b6b4b266b6a5fa76b133dfb6aae47396a7cc6b86a6efe646a6de4336a4a89e86a35240d697e957d6975327c68d3c9e268c3edda6813567f67dfd0b4679a16e3672a292766fe6eb066867d1f665f90e965a59d67650814ea65028c0a64c4d9736442fd3164394c8964365e7563d0a3ff63a6159c639e2a3d636f181d62b2c191628ad0ef626d07c061df72e56194e1f461061bd760f5c4fc608aaf58605f724c6017b4535ff8ffec5f6c2e605f5cb8715f40a30b5efb92465e918ebb5e59a7645e0c30665dfcd5755d4535645d11de375cbd8ade5c746e5a5c433f46
  | 5, 7 => 0x7f089f307eb385337ea8d5177e4626067e2e4a707dd799427dba9f197d9e181d7c78b4a87c77aab27c5b43fd7c4141777c277b607c1ba1ea7be996867b86ccb67b1b024d7a564df5794e1f687914af0579118f2578f4d1c578bbbdee7898debe7896ff1b786be01b7835359e77c4aa2b779fc60577217c4b771c6f4d771b51be771a3e2f7714768c7659bd93761a404876002dc87558e68075108e6974c6808e7465e99c744c7062740587b374026ad173e79fe27377b22673418867733db6b073275a6072ea4c6e72a770b872939c63727ce53571d6b20071b7e4017199da917167d63b713e2e74711d6989710df43170240dbe6ff47efe6f9af3566ea85c51
  | 5, 8 => 0x91a53665917d68a390fc21d490df10548f6a161a8f57de958f41ce8a8f14e2f28e5387278dae0e608d2749e08cc3cc0f8c8eefb68c6f3e2d8c5accdf8c53b8008c1e022c8c1ad6d28bf3afb68bc1ef928b96f1d48b95354a8b3897228b2ff3968b2c22768af6e92a8aad38f88a8d2d978a86d51b8a5196998a4df3ed8957930c88bf6d9088459fe7879ec296877b208086e87c5286e139b886db470f869403e78612f35e85f6345385ec28ea85a4531a854c821e8508024383628715831c8d1b830af4b982dab89582cf473182adb30c829b06fd826a76b182682dc981f38e6181131b8180fe78ee8084cb73805e46807fec20777fd961e87f7301227f3966c7
  | 5, 9 => 0xa1def270a1905001a13998a8a12b0a6ea11eebd4a0efdcb5a0e0b76fa074f2d3a0195236a00014619f461f919ee234c49e20067e9e1cb2d89dc7f74e9d3a90e99d3a75079d05771f9c5902149c32de179bd5cc809b8b9a3a9b6dae049b5aeefb9b4dea5b9ae695e69a67a3809a65fb3299c06c6599b04cd499a253b0999bb831990818d39857781797f2c1e297b51f62979f466f978de687973613e7971a1de0970783af96f3738596cea28196cbfded96b3783c96947615968a95329661647995dfee2595cb39a495c08a00953664709497253d948064b493cd489e93b28b629380964a937a06379365775592c446bf928514f2924448929238e1619210ebf5
  | 5, 10 => 0xaed0af38ae8b8144ae7afdd8ae72b414adfcbfb2ad88b5d9ad73f743ac9dcb0dac34acacac334dedac0f9e83ac05b5dfab02ae05aaf442e7aad9a8dfaa9d616caa3fc014a9d21039a98819e8a942120da9415110a92c5b08a8d07e87a8aae145a8a40425a866ffeda85258b1a843b01aa834c53ca8052d54a7ee5c98a7bb3703a7746e2ba6cbe84da6b77396a6ae8f49a692570aa666a7cba62ccca0a57aa85ca54ef5dba52d2384a51d6ca5a4d03cfea4ca703fa4a50116a495ffc6a4561f5fa3edc583a3ed1777a3c00d5aa38f5e29a33fbf13a3266586a30b43c6a302afd6a2f2f037a2d81e31a2bcbf9aa26f9434a262dd69a24edc7aa225fb69a21e9483
  | 5, 11 => 0xbff71be8bfdee736bfcce11cbf52b650bec8956dbe6d4e83be4fccf6be2a3903bd8b0cddbd434ed5bccdb8acbcb4dec8bc9aaea5bc71a0bdbbffd10abbb3b2febba355d5bb9bf1d4bb7f0d0abb78d306bb663c00bb63f907ba09726cb9a896cdb9856f2cb8904d17b82b0631b7eb4960b7bb1875b7a280f7b76d9f82b7682eb2b7323898b719eae7b6e58e62b6ca428fb66ee2b1b64c5587b60b6c3eb5393358b519156db511fcfbb4a0e42eb47f72a2b46faa19b446d078b36c5073b34c3288b31acb9cb1ccf284b1a64ad1b167a0dcb14e8482b1223924b0f3d28db0e693fbb0430d4cb003cc7aafff11a5afe0ef33afd31f90afa7eff9af7021baaf2f9bce
  | 5, 12 => 0xd51ccf74d4755d58d400cb0cd30c442bd2a79e3bd24ab7a2d2208c28d216d91ad21456d5d1a0b735d131dd3fd11a9b6ed111b259d0d8d12bcfd5684ecfd267c2cf83342ccf80e868cf80de1ecf76c618cf484e35cec1e1d5ce9e37e8ce0540f0cdee0714cdec38dfcde731d9cdb40583cd203bfcccf4fef0ccda5da1cc4ec46dcc01bb04caa5aecfca6903c5ca3236b8ca04c06ec9f55eefc9bbbb9ec994d2b2c97b7e83c944f376c90d48efc89c20e0c837dd89c81ce2a1c7c7efcdc72fb8fbc7137ee0c6a69a68c65b96f9c63678c4c62e8305c5dd78cfc5c4c33dc59f0ba7c514d737c4cd126fc461daa4c435cf22c2a39c66c1002136c0c2cd65c04ccfae
  | 5, 13 => 0xe38112f1e3531b91e3503fede33b62ece27e1b94e23a261fe1bcb415e1a61b0de13b1853e0d24a60dfff255ddfbce704df6be753df2c4540df0049b6defcf8aaded0e1c9decb6636debc6972de86eb78de6c3ea4de604e09de3065dbde146bb5ddfc4f50ddc491ebdd4d27fddd2faf1edd03601ddced6690dca4116fdc937261dc3ad72fdbef318edbda6b53dba2b1b3db3ac0d6dab2d063da52c9efda52b142da253d53da134b94d9d68b4cd9d5ceced9d01cc6d9be8b32d9b54f97d9a3d2a6d982cc04d87b799ed848c9f9d7e2e9ecd7945daed72f5396d6f5b3c3d6ac259ed6a84183d6a29048d66330bed64a465fd5ab600ed5506f78d54b898ed54618fb
  | 5, 14 => 0xf164861df14c44daf11ee2aef0ff3c50f0a9c115f0a599eef073be52f057d93df04cb687f0242a30f01f5531efe6ef28ef53360cee91eac4ee83eeebedd570abedc21038edc1048beceeee67ecb25aa8ec6ececeec37bd21ebf1d38bebd023e2ebc850a8ebb39dd7ebaee302eb8b0938eb6fe8b5eb699db5eb4a1282eb113154e951ac40e92310e0e9168980e90e10ffe8653708e830a4fce824540fe7c31847e78d12e4e78832c1e76eac82e75db461e6eea2dee6e9c338e6a41444e6706087e6567d62e654e14ce64d3ca6e60f993de5c2ca9de59fab81e54acabae4c6e918e4b275a8e4865ba4e44287ece42af82de3dd81ade3b3fa9be3afcad3e3aa0330
  | 5, 15 => 0xffbff598ffbce903ff245ae2ff0a2d33ff0391fefeac88a2fe98e389fe93a442fe3ac309fdfc2874fdd7b41cfdccf36efdb4fd44fca003c5fc223ce8fbed6b39fbaa4fd8fb733e2bfb58b6f4fb527edcfb472959fb0a4fe0fb048a3ffad320e0fa978a24fa7c18d7f9ceacccf937a75af8e944a4f8c45ec5f8b38ed0f898ae32f870736ff8240d96f7fd2160f7f09749f76324fdf74dd299f7229a7df71b6a56f6f52dc5f6eb88d0f6e7233df6cac981f62f5e44f6218143f5eed5e7f5932756f53bbab4f527704ef4eaca44f4901f81f46e0476f4310abdf3bc3581f38d5a9df3732364f3541c89f31927bff311e05df276a3faf19a72f9f182b1cff176a3c2
  | 6, 0 => 0xa81750c0a7363370a6f6a620a61f3bf0a4b88300a325a5e0a11b0e409d01d8d09ca2f79098c9c010968ea900914359208f19b6308c86abb08a395a00832c3ab082d3bb0081d547007d4066807d2701c07770ca50761e90207226a630702f74d06e1bf7806a01d97069e79d9068cbd2c06178eeb05fe0fbf05ebaddc05d4537305c9445605c51afb05c2e5b8059e6665058d4978058847cc058527ec05616d1d05427a1e052f611f04ed04bb04ad049403929178038dd6f602f6f60702ccca40027a40b3025a0a1d021a976301b798360171f03a01487c40012b0094011436ec00edfc5c00e448e400d0f134007b96ce0072984b0062d542005b38a9000347b0
  | 6, 1 => 0x120d863411eb88c611c2b028119c4df611958b271189b0ee117b9b0a115fceec1156186d1143d8321140a461113a8dba113826011115f3b1110a812c1100b5f310d5e71910cd377610c8384510bda59e105e9732102112420ffd50880feba7040fcc8af90fb15de10f7c6e260f524c3e0f2a314a0ef839870e9f36a90e88dd680e3575430e0805bf0dee37fb0dbb5ba00da478c00d894ba80d15dc7d0ce735d90cd253c40cce63120cb8ef060ca0a5620c7f22610c70a7320c5a25770c4f79860c4291bd0c41349c0bf8e2700bf0396e0bbbcef60bb393cd0b9b29220b432dcd0b2c56a00b0c4c850aba589b0ab9becd0ab23f7c0aa1e3370a85c51a0a817f37
  | 6, 2 => 0x1a74ad3d1a720e0c1a6a4a2b1a558ebe1a52daf01a4d739c1a2ad3771a1222ad1a0a128b19aa4900199f2bc419935e631979b26d195f0a50195a4f7b19530258193c1868193a5b44192e8de318f3582818c750c718a7ca5818a20ed7185645811829c0f01821ab95180f977317fa5bd417acad22177dcf07176b1a411732ee101730b6161720d1bf1700d79216fa6de216c52f6016afde9316679cdd16248f1a161da68c161cc1431603506515d6ddb415cfc08815a0be70151a18fb14fc8c9114d547e014960e581452c78b143f18e613f151f313f002c213bdfd781376022a1350804c12a2c9fe12914f6a12550207124deffe12483c3f12423cfb1218abb3
  | 6, 3 => 0x239343d52385a21d237b1c762337cdc02312c33d22e1e22b228dbff12278b91d22703f782264a94e222be8cb21eaa55f21e5d39421de4b0821cebffc21aea2112185dc322168edd52167a1fa216038a9210bf25a20ada2c3209b4ff62018f0af200b068d1fed9efe1fd968bd1fb3fd691f6d56951f612e861f57c60f1f37df861f35f3c21f2e1e481e1cfc8a1e1b95bf1e1a2fba1e0a5f821d944ba11d92e6271d8ae32a1d856cf81d825c7a1d43eef41d3667181d2777031d27567b1d244a2a1c7437ad1c6fa6011c686a4c1c60e7d91c353e581c31589f1c139a9b1bf470101bd883b61bca81da1bc603421b81de3f1b5f9adc1b5a941e1b130ee71ae6a9b3
  | 6, 4 => 0x2ba742a72b7c8cba2b7765592b54adef2b42de532b13ed9b2b03c8442afe25bd2acaab612ac37c4c2a904b9f2a86ce8c2a7baee52a14fa352a0b91be29ea8bf929e43aaa29d6ed2829ce73c529c39fc329afa9d5298e8cde297347f9296f9ffa2966ff6c29018ea228f9de4e28cdfb6928cd1c3528bd821a28a676de2846b1d628436f922842b0512809866527ff330127e80c1b27db42b227d9ff0c27d9e6fe273df2c62739cf1e2723449526d993f926d55c382675cd6c25e9aa8625aaf473256ed3c325631d9125157a382511bce525013f4b24e8ffa824c565e924bc818f249a151224424416241e75d024017f4e23f8145523edfdc723e9c98723e59100
  | 6, 5 => 0x34fc63d234da476234b0a7e534b01af634a85e03349e05c7348c761634895f30346a59a63421f46e3400e6f333eca6fd33d6670933ccde0933b5400833ada9fd338b7bc533392e53331e190f32f67c0032e3381132acd74432731c7c32510655321f1ebd321400bd3205e4bd31e9cf583169ae3c31629f13315cb0ff315b027a315461203130f11e311dcebd30b2aa6c30ae5e9a30748fec307307052fe458f22fb357da2f7931982f5f66f32f3058612ef34e372ea624202e9caf902d8debc42d699a7e2d63757c2d55b0c42d20e6362d08502e2cfdaf4b2ccb24ed2ca97c632c999f432c8ca88c2c66de412c478f282c2ba6c32c06f89e2bbcac362bbc17cf
  | 6, 6 => 0x3cef0daf3cb61ca33ca60cd13c81f51c3c78bddf3c6da0a33c16750c3c08d0233bf267513bd19a6c3ba04c273b576e793b388eb53b28c1d23b26d2b43b133f053ad429363ac6721f3a85c5783a159d6939e42410398708a7395bdeed393a3b90390eb71b3904469838f6a34138eaf63638496a343847be1038355f5837ed8b3037d9629c379a4ccd3799e59b37916e3637778c613763c881374baebc3740918037397a4e37268366371896cc3710fa3336fe906936dbc10036a85259369a4d123689a14336407bef36305869362a5f56361d64f6361c2e5e35c48b5135ad773a35a2d593359ff3cf359b38fa358321713544174e3527df7d351e7a0c35187f47
  | 6, 7 => 0x45c9a95745c70ab445bf42a245b7a609459c1d884599c0a7458bc425450c8b4a4498653e445c317e43f3695f43f29ca543eb9c0043d93183438880b24381608743592729432c6758431eada942f49d6e42da9c4842d8c28742d59a9c4299dca0428fccee428d2e4b4288a1e24262411f425cc50f424539e5423d05a5420694b9418cae34417aee894144b4c8412ea93e411093794104259a40dfe44840d23aaf40cc54ca40b127b240ad272b409f551a40594fc7402fec6d4000f4103fbfcb4f3fbbd1853f63e6a53f4a0a253f42ac8c3f39e39e3ec1549f3e8750fd3e72efb63dd50fb43dc740113db028123da88b793d95d1eb3d676b543d3a40dc3d333ff6
  | 6, 8 => 0x50dd233550d5736b5084eb6c5035c8c9501ba0664fe91c144fde66644f64fde54f45f8dd4ef7528f4ef475574ee53b074ed0af5c4ec8edda4eb808874eac10224e3499d14e120b6b4d42742e4d3139814d19ddc94cfeb0b14cf47dc54cef03354ca6f20b4c9a35324c7768a74c4f03154c4079e34b64569c4b0a01de4aeed4c64adc06a34abc2d084a8168f64a6f9d3449f61f1b49f357ec49bc95e449ad79fa498a5610493d8c3e48d063d348836b2b4876218b486c111d4832244b4829ebc54807ab6b47b41cb34735c0cb472d45c846ea479546ccef4046c87548468e4a1446824c8346671f6b465417d64630b008461675fb45ff15d745dc8d8145d2da7a
  | 6, 9 => 0x59ac8744598508f1597a6273597529b0592498da5916ad9959045b7258f816ee58f2444658ef407c58cd49c558c5430658ac8a7658a7e6ee5833dc5b58272b3457fb341757efe34557e5053057c2dc7b57a8497457a065a5578c603c5760c45756fea4e556f48d2756d5f54b56430671561d385d55c8793355bdcd8d55b88c3d55a2a075556ff8b755439753552b9e1a5528f85954dfc56454be25a154826a5c54706193545da6735443881a53e31fd353bf68d0538378885355dc6e5354a2a252dc314052cdf97452bc4f2c52aa118b52928e335276a535526e8b6a525ddb02521497e25209baea5202ca4351cf777e519e134451356abd5113558c50fc70ea
  | 6, 10 => 0x6191ed3d61061bd760d17c1e60cfa8bd60c4e68d6092cf6460784d756070ebc7606bfe986033e78f60255fb360104b9f5ff763025fcc7b145faeb4635f9f98b75f8491825f4ea8085f35397f5f32d0da5f2b9dd85f0c309e5ef753c95eb1f9355e850c2e5e81c4ba5e77b27e5e5810d45e39395d5e1545ca5e0f9ac35e09a81d5dffffe75df55e6a5de7cbe85ddc3dc15dbd96515d95cc545d854b205d2257195d0143165cfa0b265cbd86995cb4e1d55ca9ddb85c7e8a445c79cf6f5c737ccb5c5e14625c54592b5c42b7de5be879b25be4493d5be1f0cf5b88e5c65b68e88f5b38b71b5b16d7eb5a8c2bac5a6795f75a57825f5a48850659d2583e59bcea00
  | 6, 11 => 0x6a6fe8176a37bd9e6a241ecd69c7776269a40b5c698be1a86935906968f602de68ee386d68c366726891325e68759f9c684b788d681479506810cf1c67dfd0b467db8ad167cd6ed1679a16e36793ec5b6768cb32675da967674c6b7c67243b1366c37efb66c2ca5466ac3273669d1fcd66867d1f665f90e9664ca8b26643b58d662cdfd16629bd6165a59d67657ecc5b656e6e646523195664a49fc2649f6744648721ee647f185d64750d946474e3e5642eeec9641f28df6407f67563ffc1c263f7f19063edc54f639e2a3d637f092463788b3d636b9e6e634254ed630cc1896304566562fe4fc862d82a1362915d78625fb24961f48d4d61df329a61aa0c74
  | 6, 12 => 0x7334067d732e8fd472ff181372faca0a72e5213a72939c63723fd76f723e9966721937e571f5857771d9c8e671c7fbcb71c618eb71be638171b7b6c971b5907d71932439715e2f1b71471750713a81df711a30d970fb903f70be075c706e96d5705efa94705edff6704c5500703c7359702733177023639a6ffa2a146f7f5f9f6f5a588f6ef1b45b6ea190fe6e5a50326e2452b26e0ce8406db822146db10bca6d676eba6d5cecc86d361f136d2b11b26d0ef82b6cacb9c36c98d4546c963c7e6c854ca66c605f256c512b576c2814d66c207c266c1bc1516be55ec26bcb0ec76baceb596b8547cd6b693c2e6b4aab856b4215466b15673a6af97f006ac29487
  | 6, 13 => 0x7a4ed0b27a4ae9927a4229387a2ae12f7a0b477f79fcd36279e30e2679b37e4179b0646179ab692179aaad777914af0579057b2778cea3c078a4c1497885e185787614a27804f30877fae6e477e9eac277e3817c77e3354677d9f84377c2c3da77c0b9cb77c0a98777bdab49777d5935773930c1772912e6771b51be76dbe08576ccd83976a931bd76797b2b764423c0762c377775a48cf1755c300175374a2f7513a54f74fff55474c8504f74b2041f74a43dc374a01bda74661b6e7462b11d7446ee657436c2fc7417997a7400abab73fde09d73e79fe273cd49bb73a8733e73a5484873a2041c7393cc027392fbd07377b226736ab7c6736a674a735d5bff
  | 6, 14 => 0x82654d2c8249247e823124e4821bf4bb82168d298206c01d8204658181dcde958180a3e8812df4048116754b810252a180f7c1c080a99e7a808f1b5b8000f3647ffebd7f7feb15de7fe6bc2b7fc0e5f37f8cc0867f841ff87f77f8b57f62b4217f3856a27eea3cc17e92fcda7e770f837e46c77f7e1eb16c7e07ade57ddb7ec47dce9c877dbfdda17db73d137d95eb8a7d62a7a17d3fc4c97d2b4a777d1d59dc7d00c8167cffed187ccd03947cbc1f9c7c9cfee07c92edf87c7abfc67c382e607c24e59b7bde9db27bbfbdee7baff10b7b67ecf27b6395e07b48faf67b34c34d7b1492e17b0c15be7b03a3597adafec67ad601e67abdbfc77abb7f277a6073d4
  | 6, 15 => 0x8a9f60008a9f430f8a66c2f28a65a9568a408c358a343b478a2530878a0aa9428a09c7898a05310a89f7fbc7899e0870894e5115893cd5f88926020a89139c8c8905058a8897265587fe801e87a2962887848a618746b9a78728a10886ff062b86dce9bb86d3249186cff9c886cfcaf886cb87f886be1f5e86b8da3f86a7af5186a4ad49869da534866493f08663bcba862489c3857e06388579c6aa8557b22a8556609f8556499685379b7b8502e81384e40c3684b477f38472cb3984643010843b7d9484319e2983d75e8a839484ba838f031d83897dba837afb388363c8cb835da4d3835abc04835a9b028329e05182ed9a3b82ed4aff82cc691e82867ae5
  | 6, 16 => 0x966bc4d596640069963cda48960b4c0296093e8495efd11f95ee77e795dae20f95849b0295215002951aef4894fd2eef94ef92c194eb797294dfe26a94d61f9d94bd93389497253d947dcab994176dc5936ae8dc934b6f31932733179309631e92f4571e925650e1922d1834920dec7e9209cee691a0605f918396a7916c85bd913072a390e150e5904fc08c900a2c4e8fab2dd28f48c2288f400fe18f3a700f8ed5ab748e85e6a48e3be9d98e2116248e083f988dd3372e8dce9b868dcbe0b08db76d598d8a24218d73380f8d6250808d40dfab8d366ee48cf5ae908ccb9b348c9920a98bff06f58bacf8b48bac94fe8b956d9b8b84ab8c8adbae968aceb845
  | 6, 17 => 0xa11f9084a11eebd4a08fa7bda0692d1a9fd7adf39f74bc289f41e01d9f0c3b679e7f5bfc9dae26819d8dc9e59d52e1579d3b71db9d36b4d29d0d29209cf2ee639ce595d49cd1e4529cb109e29c888f039c76de299c2082a89be1daf39bdd201e9bd25efe9bc529e79bb01c539b8614489b820baa9b7d7b449b784f9e9b62989a9b5ae3819b5418ef9b4dea5b9a8045109a52c89f9a1089eb99c2fb3c99abb96b999ddcd29989772399630dda994548939901af0398f2bb2898e975fd98e7ee5c98c5d9dc98bf8ca998aa4ed7987f61ab986b39089864ec5d98161c2f9813d6c79807e41597a4d52f979ce99e97348d9e96fd04d496f3738596bc75a69677379a
  | 6, 18 => 0xaa0e7879a9d21039a94c0af5a9495659a940c4a9a8f9c56ba87cb2c6a866ffeda8549e0aa8457943a8052d54a7fccd0ea7e86e84a7bd3ae7a7bae2b5a7ab6a4ca7996183a775c33aa76c880aa750faada6ded06ca667236aa64b7abba63885dea63606d4a6257e60a5f7f6b0a5af679ba5a652e4a59fa525a589ca69a57f9221a561cc20a52d2384a525a723a51ac1a1a514b7d2a50e284da4d65e63a4c4559aa4c2fa4ba4718de3a45f851aa4564d60a437aad2a434fe06a416f5a9a3ea729da3b4d4b8a3ae8373a345273ba3332d5aa2e3e7eca2db35a4a2913f53a27728a4a1da96b2a1b2f6e6a1b0d083a1891de2a1704155a145a79aa13deaa7a13b181f
  | 6, 19 => 0xb2ed113db2e168b8b2daa725b2c963bbb2c79b01b22053b9b1effcbeb1ed63f0b1e609fbb1e05bb8b18415ccb1717a88b169a0c1b11c7d80b0e11ed2b0aaaecfb0a0a335b0864882b03e10b0b034a839b0165ac6b010bc9fafc1d43eaf76c5faaf5002a5af4f9a9baf4b47d0af48668caf21df34af170be7aee67750aeb5290bae962dd4ae8b13d9ae88b300ae1b8f93adaa1e6dad9546d3ad24af6cace84626acd85a90acab619cac9aae15ac8e6261ac808994ac7aa112ac3ce991ac22d016ac2116deabf98d2dabf649b5abeee3ceabe802cbabc0b8ddaba3532aab6c1705ab518f67ab4a3c3cab1cdda1aa8b451baa652c20aa4dd212aa3fc014aa3d4fc4
  | 6, 20 => 0xbc85a972bc4d537ebc26c126bc09ac58bbe04faabbd0492fbba30b7bbb9986d2bb663c00baaffa71ba6b3c55ba5db8c6ba4e1ae6ba4c0f55ba37939ab9ff2479b9ea7735b9e8d267b9d5aae3b9cff1b9b99cb93cb985009db972386bb968f4bab86ab0b5b85bcb68b859688eb843a17cb8324194b7fea5c9b79df201b7983c62b7965c42b77d7b31b7625c80b75b5db7b7589a4fb6fd36d8b6a80914b69bce7ab670e8d6b656a56fb626eda6b5d501fab50e0c9bb4e52d70b485dbe8b47ea4dfb47c2ccdb4753160b467ada8b45caaf1b43b004eb4218f70b3fe7b55b3e48b38b3d2fd2bb3b2ece0b3828593b37579e9b36e2cabb358aa54b3172bb2b2f51681
  | 6, 21 => 0xc3c9388ac3c6cd88c3a8371ac38d12cec32ffbf0c320f7ddc31f4212c31a444ac2f34348c2ee6deac2dbc82fc2bab051c2ba621ac2aa303bc29dbc62c284a12fc2749059c252acbcc245eb66c238e1ddc216282fc1fab0e7c1c05db1c19ed1e3c16fcc02c16de630c1557cc2c13068fdc0dab955c085ecb8c0734fb0c06bfef8c066cd23c03a9dcfc00b4f31c000cf4fbfbf85dbbf79591dbf67b4dfbf63dff9bf3c8d6fbf28fd0fbecbe1cebe6e3ba0be66b88fbe5d603ebe3e6c4cbe35f7eebe046eb8be008884bdfb91c2bde62241bde1813cbdc60a32bdb0e0cfbda0dcecbd4c104fbcf5972ebcd533e6bcc54b85bcbc36e3bcaa8a54bc9aaea5bc8acd5e
  | 6, 22 => 0xca1b0129c9d51793c9bfbec3c9bf24a8c987905fc97c365ac97b9dc5c94b37bdc9440dfac93f6a5cc8e4db76c8e1bb57c8d6b852c89413d9c86e5060c8511395c849636fc80b7e56c7fd0f2ec7e33977c7bccc92c7b7b14bc7962537c791691ac7728357c76a2f79c756fa31c75283dac7502f59c729db00c6d3811ac62d303cc61d720cc6174aa0c60ab654c5ea423bc5e40ca4c5aecc9bc58a174cc587d691c584cd20c5744e5bc56d5a1fc53bb67fc53ba72cc51baebfc514daf2c4ffdb04c4eb5f49c4e010bdc4d469b1c4bed47cc4b2f028c49ef96bc49b647ac4856fe9c44a67bbc4421a51c441733ec4152159c4092cefc3f3ab47c3da31d1c3cd08a0
  | 6, 23 => 0xd22d353ad21458ffd20ac5e0d17462e7d1577f64d13f8310d0fd9281d0e03d03d0d89fb3d0d1d1ffd0cb164fd0c68d54d0886c07d0754c6bd056b5eed0515167d041def8d0012b12cfe3313bcf8ec9accf8a4c08cf7af00acf492fafcf46d03bcf1d8d99cf0226b6cef53eedcec1e1d5ceadf052ceabea3fcea30211ce4dd652ce49f4c9ce46da03ce180770ce164e56cd6970b2cd342c67cd14a0efccf4fef0cce85c4bccd61f2cccc65249cc792a77cc7481eccc4b248bcc2d8388cc261967cc25c419cc22fe44cc0cf3d2cbdc6ef8cbd8d633cbcac623cba44893cb7f9debcb56f506cb5642d0cb36eb97cabf1ae0cab3f497caafa204caa5aecfca4432e0
  | 6, 24 => 0xd91337d5d8faa5b2d8f9ae1fd8f63781d8d053bcd8cbd31fd89cee48d865d07ed8609b6bd8536ba0d7d5fa79d7d13fa4d7c729bfd7ad077cd7a6bacdd7a0dbc0d77a1df8d775a1ecd7326a7cd714e24cd7104e0cd70574bbd6d6c9f3d6927b3bd679973ed64f01d3d647aa91d6400df8d6169a2bd6032d7cd5c7386bd58b8f82d5710815d557b959d55536e5d526bf02d4f49e87d4ceccd8d49e9c94d4891d3ed4755d58d4732b13d463e80bd44e91f7d44058ddd439ec08d3db1b43d3d71f83d3d29e6ad3910924d37ae575d3418e42d2f2e1a7d2f21d06d2ee26d2d2e23556d2dcbdc2d2d94231d2ad1fe8d2aab521d2970526d2895652d270e034d24f51aa
  | 6, 25 => 0xe1a3a030e19a0c00e190cff6e1744daae139ca67e135a87ee0fba812e0fb7640e0f3d9a7e0eb83bbe0cc43bce0a6e0ede0a36057e0719b81e053340ae03dffe2e0288874e01420bddfe0dc58dfde9223df7fd912def7caeadee14e7fde92fa6ade8b121bde670cfade348b6fde26f9f0ddfd62dfddde831bddb8521addb0b581dd8fc2e2dd60eb97dd5822a9dd38391bdd091a9bdd083beedd042379dcdb3feadc8d77f3dc5cf630dbed0874dbb410f6db8c6b62db657eb1db51547ddb4a9c85db00ae31dafb7951dae029b5dabab6f9daa274e4da96fcead9f8bd70d9cbabb7d99b2364d981b566d98186fad979ea61d975ad84d956cdc0d9568233d94700dd
  | 6, 26 => 0xe94453a3e932ec8fe9104c6ae8eb3cb1e8d00f99e8bd0804e8bc6a61e8b969d5e87d4502e864dc9ce8457dafe7edacb3e7cb4b19e7b08ef1e7827e65e758181ee7146a29e70067d2e6ec9d79e6bd360de669969de6506356e645f105e6135f1ee610f9a2e608eb82e5e6c969e5b16048e5963330e5955786e554b453e532ced6e5206a44e4ea0671e4de95fbe4c48b40e4ae2a13e46f84e7e44cbb21e43e36b0e43552a9e434b506e432f9a3e42db610e42aa809e41a4f2ae418dcaae3f4c537e3dbdd98e3a302b8e372d130e369e45ce30a93e1e2d9b064e2d982b5e2cf7141e2ae058ce25dc2ede25b7b1de1f23cf1e1f189e4e1ed12f5e1e8a0f2e1d91e2a
  | 6, 27 => 0xf4c6adedf4ab0cc4f464486af461457cf4260987f416d68ef4070372f3f81f52f39f7558f39f0860f383db48f379b7baf365579cf34e46b2f31ace6ef2baf216f2a0a967f27d862af27c1c4ef1c9d71cf1a5fb67f195702af0f26d41f0ee0f31f0b03193f09d89fff0652bf7f049fedff00f0d44f008af2beff74a55ef4a32d1eef2025feeec7cedeee7a2c2ee9fcee0ee519915ee075b1fedd570abed946b83ed63ad96ed2a7d2fed2207d1ed1a5817ed12bb7eed0d6f1ced06dab9ecadc7dbec99b6fdec945826ec8120f5ec6eee8cec19ac9cec16c0f4ec06e3c7ebf3463eebe380a4eb9f4f6aeb8fab93eb6f8da8eb60b339eab43e10ea9aeb45e9475e4d
  | 6, 28 => 0xfe91faaefe52269afe3ac309fe332670fe0d7358fdb41ff3fda9f5a5fda1a749fd910250fd6ebdc5fd3ca476fd38bbe2fca41264fc840dcefc62677bfc560ca1fc2a3ab4fbcfd930fb6ea109fb69e634fb184a31fb135d02faa79ad1fa4df55efa4cf9fdfa40e678fa1139a2f9d66c4ff9c9b485f96127d8f95958b3f92461a7f8e944a4f885d502f87fd4adf870e739f826bdbbf80b90a3f7df5741f7dee3edf7d8e8e5f7cee0c7f7c23afbf7c1af1af79e24d3f78ba577f774199ef7665bf7f759f34af74823d5f734eca4f71d06d6f6ddd4a8f6dc9948f68fd81cf6891439f67e0070f64d9423f63e28f5f5bb8eaef5aa9f47f4fbf238f4eedce1f4cace01
  | 6, 29 => 0xffe5ed26ffcad281ff7cd9fdff5de535fec4ec02fea2cf92
  | 7, 0 => 0x2616333a242e517f241a322623f7e92422bc7a4a2194e8c9210abe04204879841facb8561f829de11f7033c91f1124c81db20a241d13697a1c8c6d131bb76bd81b4ab5af1af698e819ba1ec419898e1c19756bba18e4d82f18c9ab17187d8f6f17e3da93175bcd9e16679cdd160fcc4615f49f2e15aafbc6158fceae15118c4414bc681a14b23fdf140214ae115886ef1157e94c11517b4b0e7023560e1eaa860dd0a4c30bf0396e0b101f8209e86dfb097b2278097385df084d284806a6168f069e79f6069c1e6a0641460f0639a976062b2079060909e405eddccc057ad9f9053fdb7b0514ee4f0447b54c03eda5ec039291780352024a0301517902a51099
  | 7, 1 => 0x460f770545dc8d8143aa6ef042dd373542d59a9c41596a6a413b5f0540f974af4058deb63ff40e363fe1c5723f42ac8c3eeadb903e98d2273d6e2c573cb8f94d3c78bddf3c62f9e53c4a71d63b576e793b388eb53b28c1d23afeaca03adc66a73aad9414395bdeed38b88ae8384fac783815205b37bdd50337ba67653752c90a36b08dcd3654b14c3645a90035d42d943478c61b33ec86d533e95c013321440532dabc3132d8cb4c32acd744321432e1312b9b1430d6ffe23059e93d30521c542ffa94c52f41e4922ece6e812eaeba5f2d7d106b2d2846762ca0dbd52ba0e59d29af788e29116a512835f8ce2823b51a27f7ce2326e19bf926cd203e2694b11d
  | 7, 2 => 0x7234d19e71c84d1a704f9b9e7047c66a6fb56d036eef96c16eb024076e9aaffb6ce534486ce0611a6c7b909a6bf371d96b2fc32c6b0cda836a9a7a2868f4ceb268cf3d366837ce9a67dfd0b467d2fe1a6779fa3d643bcb12638da07f638866ec637a6c02624070e560d0de435f507eba5ee478fb5e2afcce5cd99eb85c83587a5b7628385929e4ca5916ad9958da824558bf552d58a11c4f58808c99583c4bcf58310c3855d9e04755ae3e4a5580c95555659c3d54bf0167539d73c75246ecec522bbfd45224739151eabfb350d3c35450cb25784f66dc0f4e7a1c6b4d81105f4b5bf36249ad0c0e4970cc8e49692ff548f8b064489a59ed462662154617139e
  | 7, 3 => 0x98cdbe3e9812195e9725d843964cb5f7963188df958f6af29587ce59953c038294d83cf59480ddad93eaa56c935188d7934b6f3192f78934915af28d90253ae58e7b60388bf6bb2a8bf27ac28bed52b38aafbc5e8a2872cb89f567b689bd03a78945e20989202c73870a39e186e3004086db63a7855cdd6b853d32d184546d54843d2398832394b5826826e882035668819395d9816ad54980538a1c804e88cc7ffebd7f7fec20777f3856a27ec1478a7df55b907dd631057d062af27c1933297bbf2c267b34c34d7a58c20d794e7baa7914af057857196b759fbe6d74b7e80b748120a37436c2fc74126c6673f775a673774c1c737400997353b39b72616486
  | 7, 4 => 0xb817ab25b79f8e82b784616ab751b9acb73e4428b716f59ab6522288b64a85efb37fd439b37837a0b317d927b2fcac0fb2ce1606afab1719aed579faae223ad8ad1d1118ad01e400ac515e29ac3f49b5abc90794aba98c89ab087c5aab05233cab028499a91781c0a8d480a0a86fb020a8640d78a848e060a835d8cba7be4e76a7a8cba9a6c6be5fa6c673b7a58c2fe5a53a3b43a530e5ada50e284da4f920a9a4ddf391a46eef40a426fadaa3f167cea3e855aea3ae2370a3a686d7a38c974ea16a22aba145a79a9fb6d0a99db35b619dabbec89da04c4f9d0893a99c7b86cd9c21b0549bc5e5059b6bd24e9adb565a994ca46b98fa57c198f2bb2898e7d3eb
  | 7, 5 => 0xe34b7d3be2e6acbbe1ccd6d3e14790c3e0288874df3c9290df1b7ab2df0398c0dee86ba8deaec489dd291c64dcbcbfbbdc8f392ddc466ec9dc175a6adbe19e49da56ce15d9cbabb7d9a484cfd8de0600d8bda17ad7662388d628af5ad62112c1d583c511d4bc95c9d491179fd4755d58d42c471fd344bad9d1e789e0d182b960d134b39dd08351f3cf99e309cf924670cf423319cef53eedced404c9cd6708c2ccafed12cc3fac67cb17515ecaa52767c93f6a5cc5bbd83fc5a0ab27c532dce7c48a553dc2e989f0c2ce5cd8c1e0c77ec1d923f7c13068fdc0d914bebfeb6912bf04180ebe9f478ebdcaf761bd5bebfebd1a7810bb9bf1d4b9c6c625b98a0a69
  | 7, 6 => 0xff45136cff34a24cfc1c99c2fbf2f866fbc9b57dfb710033fb6b3818fa8c0fccf9f7dd24f75095aff72122fdf69f542df697b794f5a92930f365579cf1ebed43f14d5bc6f004eaafefae6121ed387f54ed2fdec6ed1d4acbeccb0e46ec8120f5ec224d2aebfaccd8eb9f369feb7fc965eaf55d81ea312f18e9f8bff7e96d180ee9287a9ce875cbbfe874b84be8457dafe78a70b2e6bc1dcde645f105e6208924e5926511e57737f9e50ba146e412e5d9e3be9f8ae36264dd
  | 8, 0 => 0xe2354b11db303c9fd0d157b6a7be4e76a2db35a4983672418151f4be6bca2ef067219c70578aea253b576e7914f99a1c14de6d04058fe465058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c20600000c40188040060980031820000032406201000002801c408000000603881000002026410080000404c420100000808904020025410018c10000020864900800110400e30400000001902060001812204c10000000000001000d041081304ca9800918280800001080388040000000000000000000000005000000000c205951001210501000409884218080081120c4301000000000000d95310123150100000000010838008131048301000000018a20c000000000000f28628246220200081410c9301
  | 1 => 0xe0050491310c10000010803100800020180e3040000064988402000010831480c00000040710200000104402040000062988402000000001840c0062824621820000000000001000002401440200404c5310c10004080c07182000000280e2010000040890402000000010440c000010207102000002040e2010000000014206000000001440c006a82440982000000180a204000006880c40200000c4028804008420062982000d420406304000004081440200000060388040000102621008000034081204
  | 2 => 0x220800c6080035011018c1000000006288180000120c42010018a62004608000009131080400001884210080041410813040010262988608000000002840400a018a03182000020280e304001220100c60800520c5018c1000001a240900800001000e2040020a821026080000012310804000009007100800162040e304001aa28004608000180a038c100000004031020000000000004001224080c6080010440018c10000019264100800c4048c530400180091826080025412204c10000010a421008000020406204
  | 3 => 0x1826810260800000d02048040062a0864982000003140e201000000001c20200058d0204c10004a82203182001503140a304002a22000c60800504c4038c10002002420982000001400a201000002801c4020000006028804000018a62102000d004881304000006481440200500c5028c1000002126210080000204c920100000091024020020491038c10000020a64100801403140e304000004099040200520c5038c10000018824100800950080e30400000680924020054081038c1000001a0429008000014002204
  | 4 => 0x2a0628046080000040018810000009003100800511400e304000008018a40800504c4018c10000b20262182000d524406304001888018a6080035406028c1000a418a6218200000000061010002c2801c60800001012108040000188071020009500806304002a26200c60800000c5018804000009224100800003240e201000004289040200000c80188040000014031008014134085304000004080c4020000806028c10004092203182001510180e3040002a030146080035081008c10008a10262982000150180e304
  | 5 => 0x8210240800544c0018c1000a0988051820001641081304000006210a40200000502048040020a0860982000d100806304000000000c20e00204d1018c10000000005083800001440a20100282821926080025500314c100062988051820000020484201000004281c4020010440038c1000001826010200148314c03040012a0301c6080004402018c1000a890203182000002140a2010012a0918a6080020411018c100048902071820000020485201000006219240200000c0038810000020840900800000280e204
  | 6 => 0x6001440800000c5008810000000062080800003000620400282821826080035411018c1000689a040982000d12040630400000628144020000081314804006a10220182000d50180e304001a8829026080010440028c10000020a4090080011204063040002a0918a608000008531080400001a205100800c13000a304001886800c608000008501880400609a0209820014831402304000004201c402000000013440c004a82007182000002100a201001a84888260800314c4018c1000689a003182000003200a201
  | 7 => 0x4088040800000c401881000001a2409020000000085104000004280c40800000d101881000000006208200000410c92040000000192202000009103881000000800510200000048c42040000040804408000000003841000000002488080000340412040000060902408000000202881000002026210200000204c5204000000018a202000000020440400000004288080000000c8101000006480c408000001220481000000004208080000048c52040000048880408000000030041000001220310200000410c1204
  | 8 => 0xc20800000c1008810000010a011020000030441204000008418a40800001052048100000024609020000034085204000000001420800000410288100000188011020000034440204000004098840800000410388100000020031020000031406204000006201440800000d000881000001220110200000044062040000000090202000004101881000000a207102000003240e204000006800c4080000011038810000010a071020000010402204000006201c40200000d00188040000024429020000020441204
  | 9 => 0x32441000000004088200000000c1104000006801440200000c93148100000000010820000024006201000006298040800000d1214810000012007100800002440e201000000008220800000c9008810000019007100800002444120400000090824080000051300810000002464902000003444120400000409804080000000314410000012260102000003140a20400000608144080000000100410000018a07102000003040e204000006080c408000001003881000000a20710080000244c4204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8830081006830040d0003c1c0d0602c080a020241004038180a04018080200
  | 5, 0 => 0x148a04e0c1309448230d08842200f07c3c1d06870301b0d03432180b81c2c0d0a8502612
  | 5, 1 => 0x148d0783b1d0341a391c0dc6c351a09c48330a8c86218170c0322f140b85a18038b0562a
  | 5, 2 => 0x279380e152683098371a02c964a1705c9248239188a0d22054860c011083241200fc7c3d
  | 5, 3 => 0x60547e2806150b6272b078685a2c8ac5c580395c1a1a2b1541a540f94c3c5213944a015
  | 5, 4 => 0x360d0d62a0389cd46934034ce0d1a164cc2032868c86303988c241300bcbe5e2e81cb845
  | 5, 5 => 0x398dc6c071b0dce46535808e221039c45c6d1c1c00e0d098987e6f37194c2211108c506d
  | 5, 6 => 0x1f834180d1f8641a0e249dc527606834ba180b144580d069d4180220030181906898e83a
  | 5, 7 => 0x68acfe2b3f1cc1a18038341a2008834fa232403476073e05cf60d3d0bc2a45329e8f278
  | 5, 8 => 0x886018340e0b05e2f148d82a2806a0c0e31061cc3007061cc40820388d021a060d9000d
  | 5, 9 => 0x6a2060411a144300c0c21cc286160fc5e850fa103011060d060330681c1a0c34860383c
  | 5, 10 => 0xca448e52068347e4d0b97842872e8348a3603a40d43b0381d1e2b172391a8c4585d1489
  | 5, 11 => 0x11c83e370a978840c0624cd234131c81822108fcde18438d8968a222486c072a8402a6c
  | 5, 12 => 0x681c6c0d060880407120543c602426c409a0d03132980c0ad2e2234a592a07490d5282e
  | 5, 13 => 0xb035460d159284c075128486a0060304e21241b4c44e4f87c6c9e4e931380201120da36
  | 5, 14 => 0x42aac26150687d540c188dc1863329c08a2954aa0261a53a9868a52511548620c8bd400d
  | 5, 15 => 0xf89c74b01a05418af010309c56431284eae181cc58343587d5a02348d158071e0788a28
  | 5, 16 => 0xe0bcd61530834a80d29a2d660d06a945e87348440e070383018b2458dd20b11a0144673
  | 5, 17 => 0x4d07cbab910ae0d6b70c17818302e830186f5b1bc6065069ccc807028b068b5362d0d887
  | 5, 18 => 0x1fa243a3f229b01815460dd1828011ad0e0c5a8301a0d5d06048120c0341819038683e19
  | 5, 19 => 0x38303003240857a5146890e6bc2588c328901aecec261a0d10e3a0113d6e2101034de19
  | 5, 20 => 0x339881a3f06060924822900e202360980a8c3d0341a18228704434200844c48062e83607
  | 5, 21 => 0x6115860d1d16018c20383046c1080547e301a0984c3660060587b251257ebe428844421
  | 5, 22 => 0x1b0b8b49236a243e72620305c870f0310eb01e1141a3f06294d65d0b8606e315f8b01a65
  | 5, 23 => 0x1301d8e632f2485c2103924be0d3409d200c1f9998c3f24104804e2c8c02a0d0aa181ac5
  | 5, 24 => 0x24008e48c133247e260a9ac3a871085442690683590032c924e63660848d663200885207
  | 5, 25 => 0x11120040d400b80e0c010346e2422914180c1d8d898651232c96ca0c89c742e4d120a237
  | 5, 26 => 0x1189cd26f001a59c0c27030686c669280e1806145980d2b20d600706070640d0c80818c5
  | 5, 27 => 0x288ac82073f12406aa3d09ce8a906030806b0c07c5618681159e3a239941a0d3981c1862
  | 5, 28 => 0xd1541a6969214a40c1a0d03884161a82a7346014822f1fafda219308300e69570610aab
  | 5, 29 => 0x6b581a3633834180c4697c46110617474562f355a8021b0d81a076983018171fa34763b
  | 5, 30 => 0x490b87e0d240783e0d0607c681f608602a921f8505c5e038b8da9222865ae0d600308a96
  | 5, 31 => 0xf01c1ac50c08c18206d8343c7c6d0c018b8158acf42b06835122c038085c871a365b03b
  | 6, 0 => 0x6b941a94038d0d6e40386528e3713841834060693c02700d0182006ab5be0d6f081badc
  | 6, 1 => 0x60301abf06b8d5e94060341ae91037440561a0b8040c7439c40e6140546c02010680e3f
  | 6, 2 => 0x77b99dc9476bb4acec4394034eb2b26dd0203d87c1a1a1581dbaad4a0340eb0750d05094
  | 6, 3 => 0x511ec803f503a9ec497abd050dd6e835e63879121baf17837868e91008044341b1ece4e8
  | 6, 4 => 0x7c8d0186c5a12468e16e920f63473bc528497c034ac0c068fc344010069d41f012b5ee94
  | 6, 5 => 0x2b1586c204a3edf4fa763740e024d83018220108004ed37ba93c1a24009ba342ebac1a7b
  | 6, 6 => 0x4a0301abf7f1ec5c56751edd4de013ec0402068b804eb1b80872a0303a9d4fd1c3f01a71
  | 6, 7 => 0x4a0d119031a25005021a0e1ee022b281283474c05bb007f81ddcea01035ca5d010d8ac19
  | 6, 8 => 0x6158e23474416105d7301dec2183ba9e8bf831201aed828fc92e5820e02a6c010e06802
  | 6, 9 => 0x1a1c86c0c1f9ecac9401c38470d8607cf60203b94ac0243985ee348585614911a4244c7b
  | 6, 10 => 0x240d1b802729ecac0d228e5ba2685ba85607300861e60391edd08e3db75229b0fa29caf8
  | 6, 11 => 0x6ebad243670809bb0c7e831dd1385b98691210034687b17445290e24399e11006b9a0c94
  | 6, 12 => 0x20030043606009ba0d06c5434301a08018dd8a38844dd74bd05ce9568606f0e162b4f60d
  | 6, 13 => 0x1a375d4401a464042d79a885048010a0f64906c601a13818322e1b708d0343f2e81e2c0d
  | 6, 14 => 0x62464049b0147004027339805006fc6c90b02487ce2398481e0e560d2fc40dd7b1acf71a
  | 6, 15 => 0x68e470418f01c90ad013a5de7115c123a382d069ee0706030680d060b40eef1407c0e1a
  | 6, 16 => 0x7b8a1fc397b8353c5603901d5219003540e4060a05b1e738ade6280d069411f7c8354048
  | 6, 17 => 0x4d9acac697401e36341a3b81a027d1edd50d038300e5610081cf220380892e363ba85028
  | 6, 18 => 0x50280920d1c01c040d283e06ce506036210d0f8fdd007060ba46dd4d9001a0d840680e74
  | 6, 19 => 0x1707ce30c068d004f506bf80511013a8ba0d7541cf63f841580e0780ab4040206bed406b
  | 6, 20 => 0x4d830c07b0144c8b248d8b45aea1b01c0e9b068d1d40c06035d0bf3dba4680d6e9ec050f
  | 6, 21 => 0x438085115758b00ea0740e5ee361cbb468e61a03622023d8d03e020395a4cea4a080ad25
  | 6, 22 => 0x1a424910c06bddd002063b9db0a7781cad2901100042b4dbe8900c8806ce328180805d27
  | 6, 23 => 0x7081dd048748d0f723201ec80074a3f4191f7301d29118f07c1a0756834902001009f4cd
  | 6, 24 => 0x11f85b2a1a3ea4a1f0d808ac0c2b375b80d0112004490100856496ea81d50e752512326
  | 6, 25 => 0x101c1ae97506a500c2b41dbadd75346180703889d219733a0e640011c5d46b8838404e9
  | 6, 26 => 0x393a9db0c03bd24c360121cac56709006cad0d4885c3495b74f6494a0b57e56103c45c7b
  | 6, 27 => 0x8c01dd2eb03bb50efd1b15804342e8a05a022b0fc687b1701c927b1a034770a962785039
  | 6, 28 => 0x76b5a4c02241200e674a250f71f0108df402100e40472013b9f2945f8d08b251a01de72d
  | 6, 29 => 0x73836252f85a4890501112090eb1680a5c920107c8b0d6b8d80f2850301ba073d88c6802
  | 6, 30 => 0x4d835ea2206009f21b2b1213c2e490d0561f010e5280703ba8e20c4a0d1da7b1c4c03ee5
  | 6, 31 => 0x18425ca943e251d00d7f01c73316eab5c2307b3aa40187b8b00edd75a6c1a360a8b62c48
  | 6, 32 => 0x5fbb6227b6ea5004182047a5af3993dcf602838d0f6562b030690c35be8180c7500890f7
  | 6, 33 => 0x7d8d1362b1c008180206bdc052e99c89d63f48ba8ac3f83b75fe20731ec186972c2c3e1b
  | 6, 34 => 0x7b0d0052003c8dd640390b4690f2415a1a070dc60352303808f67185b75ccad1b376152b
  | 6, 35 => 0x8292040694a374400d883763e1a1a3add60c248d004e98c8d1c4ad06158ac69011225620
  | 6, 36 => 0x7e900040c28c7c0f24248305a0770a500e20013dc1b241a0d1ba071447c3e4089009c240
  | 6, 37 => 0xd15a4e341a1c4044906809d40d0615a4e0d1cb746c384a3a6682b010822cea038b8c007
  | 6, 38 => 0x143740f3506be9ccea0103068a0013285a41770e0042d200680e077bba490561a0346856
  | 6, 39 => 0x2000835220387dec077c958047b711597e7b013a0baf774009da3903ba80e0c24cd81856
  | 6, 40 => 0x2b374504806374562d0600892481a1c4f7320608e1c34831eddc0d063f8d6366e9c43407
  | 6, 41 => 0x168d1d0026e9ec903424469da714a48c6c568fcb472e04a4bc407b1743468e8750341a0c
  | 6, 42 => 0x3c686c021c8301ae5948b00e5648bb85ce87cba8050c7fba0042d011ec1a0c244140419
  | 6, 43 => 0x1a0d08b0603834687b7bc3c050d7b8d00448162800436504dc90ed06065fae51c809282e
  | 6, 44 => 0x3d8da18dd0e1205c947f0b9e2079c01c7f240f86dcd1f3d81cad071f834600d731cc687b
  | 6, 45 => 0x6e0821a1a93bb4040d01499fa0706030ba94569222623068305c94744746c0c01395c056
  | 6, 46 => 0x740a0e4ea062509048858b846e14a21dd60203901ca0c1bc444007890822a1f74250051d
  | 6, 47 => 0x75c303e2b24068053924a501af91749840347bbe8ac0d01418362b9b880f61a4a0306cdd
  | 6, 48 => 0xd03616401fa89bae5243a8600c91009da3601251451c0c01c6efa800d0920c16375cadd
  | 6, 49 => 0x1a2802ae16e889d43824ba430379d21dee0716031ba1a759585a2b5fb988056820805123
  | 6, 50 => 0x4a0e612020f880801a91375baf61cab4c0ea95b75daeb7d1ec50348fb7492725007dbe30
  | 6, 51 => 0x6064560270900042d3db9dc4071b3dc0e491a3b9eedd1a00a3e028380890eb500ace245
  | 6, 52 => 0x2ece9ee0d01125ba491c81cac2234b7633360142c400c20c305b3b493ac800c1a251dc02
  | 6, 53 => 0x4f3edf44924bb8180c4a26ddc413d9ec683f0f958260201281283930120684020125ee94
  | 6, 54 => 0x1cbde280d2081cac027401ce30d4a26ce20730370ac3f282801a0d2b42128340388cad2d
  | 6, 55 => 0x733a2261f2400a64507f8e472ee011207e5606bc0904885b71c8ea1c0345a2d240b804ed
  | 6, 56 => 0x1a035ea71773ba14a177450ba3f8acb01a0d03a8860eb01008190b0637440e103c3a1cdd
  | 6, 57 => 0x8f8e5da697b0301894521ec90ec7343404e63037c040216ba036948387e645606c30f60c
  | 6, 58 => 0x2610c062a252fd
  | 7, 0 => 0x8fbc805397ccce2f3d9ec7df8f29ca51cb3c75c9a7a349e3e5f234794f00ee2014cc90fc
  | 7, 1 => 0x790d005179cbddd4f9794f5e4f21a00a4d391a0367cfc714e6733d9301c693c9e4f67b3e
  | 7, 2 => 0x713c8ad2a75009bb1f748080526950d1c40d06cf8040206830051f2b0d266569e1200434
  | 7, 3 => 0x4a1ede53d1a4e4187b01009bb390125090021a47c044801159bb171a3aa7a0d063a63f1f
  | 7, 4 => 0x4a12068f2793adca347c92069399cce5cb3d9ebf23f391a3dc0448950d1e47b933a27d39
  | 7, 5 => 0x99bde3e079cbca4d1f7bcf27a3499ce468e28fcf23f3d9f47de4fc014aa663472b89f2fc
  | 7, 6 => 0x1036793d93031e40d010d1e53e9cc5c0e027ca51c4f21a15a3e7b8f80a673e8b959c4f9
  | 7, 7 => 0x74251d4fc7e4cdd2dd1a499d1330149a733e1a00a4c34240d254fc7ccf868fc1a0d272fc
  | 7, 8 => 0x9cca928489500a3f3399cf404eb8fbc8f6348f80890e26e83068079c8d0f72a9e47cad3d
  | 7, 9 => 0x6c5e2f1703be64ce59f0d1e4f28fbc818347138a732a8fa506807794f5d6348fc7e2f17
  | 7, 10 => 0x9ecf654f7011edc517013e468340149a4cf203cfa7cf99c80804489e4f5e4341a0d0693e
  | 7, 11 => 0x9e4f404341a00a732a950d01b2a744f1e53d060d068349c80a3e569ece40448013e6793d
  | 7, 12 => 0x10d1c4026ebac04fc0115868023d8d0ac021a3c9d40d7e251d27b014e63f1f1a1224c94
  | 7, 13 => 0x1c51f9eba6673e2447c680299be5d07b
  | 8, 0 => 0x12090481a0d09048241206848241209034
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 2 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 8 s ws hint
  | 5 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 6 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 7 => checkCutEntry dom_44 roots_44 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 49 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 49 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_592 : ∀ i, 592 ≤ i → i < 602 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 592 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 602 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 (range_split z5_416 z5_432)))) (range_split (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592))))))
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
private theorem z6_864 : ∀ i, 864 ≤ i → i < 877 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 864 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 877 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))))))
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
private theorem z7_208 : ∀ i, 208 ≤ i → i < 221 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 221 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := (range_split z8_0 z8_16)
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
    [(0xffff0000ffff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (18029017624674825669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128775__k11_aux

theorem PEqualNP.Outside.V_meta_128775__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18029017624674825669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18029017624674825669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128775__k11_aux.upper, PEqualNP.Outside.V_meta_128775__k11_aux.lower⟩
