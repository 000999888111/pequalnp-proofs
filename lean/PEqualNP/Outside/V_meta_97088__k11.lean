import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97088__k11_aux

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

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5ff5fffffffffff05ff5fffffffffff05ff5fffffffffff05ff5fffffffffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x5775f7f77777f7f05775f7f77777f7f05775f7f77777f7f05775f7f77777f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x37773f7f37773f7f77777f7f77777f7f37773f7f37773f7f77777f7f77777f7f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xf7f0f7f3f7f3f7f5f7f5f7f7f7f7f7f0f7f0f7f3f7f3f7f5f7f5f7f7f7f7f7f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5ff0fffffffffff05ff5fffffffffff05ff0fffffffffff05ff5fffffffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0fff3fff3fff0fffffffffffffff0fff0fff3fff3fff0fffffffffffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x5770f7f37773f7f05775f7f77777f7f05770f7f37773f7f05775f7f77777f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_61
def pairsG : List (Nat × Nat) := [(45, 13), (57, 25), (60, 28), (61, 29), (45, 37), (45, 41), (57, 41), (45, 44), (60, 44), (57, 49), (60, 52), (61, 53), (57, 56), (60, 56)]
def r1sG : List Nat := [45, 57, 60, 61, 45, 45, 57, 45, 60, 57, 60, 61, 57, 60]
def r2sG : List Nat := [13, 25, 28, 29, 37, 41, 41, 44, 44, 49, 52, 53, 56, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [67333226564877]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf426cff
  | 4, 0 => 0xe7b564bdaf8e79c16d6fcf815ea8299b4d9a6ed03b036ac12d8dd5bc0a9b51b5
  | 5, 0 => 0xaf8e79c1788d0285672a002a653667d830ead967145017b203425ce7
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000303030303030303cccc000000000003300330033003300c0c0c0c000000003300000000000000c000c00000000002222222222222222
  | 0, 1 => 0xcc00cc00cc00cc033003333333333cccccccc0000000300030003000300088008800880088030303030303030308888888800000003333000033330000
  | 0, 2 => 0x333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x4280e441d4046a18b441d4b441d49441c20441c064290604
  | 5, 0, 0 => 0x1075011a45020a821d4056a08a02b50a03d5a82296ad411495
  | 6, 0, 0 => 0xd411405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffd242fd3bfffb6f7f4eb6f5afb
  | 0, 1 => 0xfffedbd6beedbd6beff4e
  | 0, 2 => 0xb1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc783262f8031ef36430000600a7b
  | 0, 1 => 0x3840e1fffc018d01acd9d29c3e0e
  | 0, 2 => 0x1f1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (19, 3), (7, 5), (7, 6), (15, 11), (27, 11), (15, 13), (45, 13), (15, 14), (19, 17), (19, 18), (23, 21), (23, 22), (27, 25), (57, 25), (27, 26), (60, 28), (31, 29), (61, 29), (31, 30), (62, 30), (39, 35), (51, 35), (39, 37), (45, 37), (39, 38), (45, 41), (57, 41), (47, 43), (59, 43), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (57, 49), (51, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (57, 56), (60, 56), (59, 58), (62, 58)]
def r1sG : List Nat := [7, 19, 7, 7, 15, 27, 15, 45, 15, 19, 19, 23, 23, 27, 57, 27, 60, 31, 61, 31, 62, 39, 51, 39, 45, 39, 45, 57, 47, 59, 45, 60, 47, 62, 51, 57, 51, 60, 55, 61, 55, 62, 57, 60, 59, 62]
def r2sG : List Nat := [3, 3, 5, 6, 11, 11, 13, 13, 14, 17, 18, 21, 22, 25, 25, 26, 28, 29, 29, 30, 30, 35, 35, 37, 37, 38, 41, 41, 43, 43, 44, 44, 46, 46, 49, 49, 50, 52, 53, 53, 54, 54, 56, 56, 58, 58]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 35
  | 6 => 48
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2b6e57f7
  | 4, 0 => 0xb35cc2346e57aa315c8d0e4e4681f2694661a4502b9e9861280fe328167fbaaa055eedd203634dcf
  | 5, 0 => 0xffd724d3fcf212c5ef09ee29e4777941daee4d57ce6c5d5cc30de60ab6679348b5efd434b2ffe0549f9986108f0b766c86eaafc585453e1e85190f236454e5c062f518bc62bb2e1c60efb9905feaed94589db6f756609765487c712944dcc05a3c0f9a5539585bfc2aec8535293d5240278dc0191d3e209b1a8824591182a434113a8f000fb5c9cf09c04277
  | 6, 0 => 0xff0cdf9efd76da79dc51bba1d968fc81d3ce8f10cad7d69ec2d474bfc2ca86c3bebd2cbba59a5c9e97a095a99048e8fc87c18fc684fccbd18168451380c37e987eff15fa7ef8ec8f7a98c06574289a006d9a066b6d2e50ac687c5bf362d8b84a5fee4da85271400e48bfad1f43a4ce574303f2f43d7b1e3a34bd92e330bf5dbd30b17a1b239e68c22286775a1e586d1a1daa182a1ae55435178028051404902d0ffa615b0feca8e60fb5c9cf0dab51f009980369058ca5bb0545f51c0306fda9
  | 7, 0 => 0xee12c54dc708d5a6c02871deb40748eeb2ffe054b03b1c5f9437159c8ff96af677cbd1824e31041e46d957713e51fe3b358f846f242a74e0196926bf17a485a0167ebc1d0bc67278
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccffccccccccccf0a0f0a0a0a0a0a0aaaaaaaaaaaaaaaaffff0000ffff0000ff00000000000000ffaa0000aaaa0000f0f0f0f0f0f0f0f0aa88aa8888888888
  | 0, 1 => 0xf0f00000f0f00000aaaaa0a0aaaaa0a0fafa0000fafa0000cccccccccccccccca0a0a0a0a0a0a0a05577557777777777ffcc0000cccc0000ff00ff0000000000
  | 0, 2 => 0x5555555555555555ffaa0000ffaa0000ff00f00000000000fcccfcccccccccccf0c0f0c0c0c0c0c0ffaaffaaaaaaaaaa00ff00ffffffffff0000ffff0000ffff
  | 0, 3 => 0xf000f00000000000fffff0f0fffff0f0ffffa0a0ffffa0a0ffffffff00000000ff00ff00ff00ff00f0f0a0a0f0f0a0a0aaaa0000aaaa0000dddddddddddddddd
  | 0, 4 => 0xffffff0000000000aa00aa00000000000033003333333333ffffaaaaffffaaaaeecceeccccccccccffffff00ffff00000f0f0f0f0f0f0f0fff00aa0000000000
  | 0, 5 => 0xff00ff00aa00aa00ffffff00ffffff00ff000000ff000000f0f0f0f0a0a0a0a0f000f000f000f000ffffffffffff0000ff00ff00ffffffff00000000ffffffff
  | 0, 6 => 0xffaaffaaffaaffaaaa00aa00aa00aa00aaaaaaaa00000000ffffffffaaaaaaaa00ff00ff00ff00fffafaf0f0fafaf0f0ff00f000ff00f000ff00aa00ff00aa00
  | 0, 7 => 0xfff0fff0fff0fff0ffffffffff00ff0000ff00ff00000000fff0fff0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x2484c5411204041010114201010420f30e420d30b410804a4248040410718541030404
  | 5, 0, 0 => 0x107213155c108040504c1514144201605520d04c15422013055107481155d201305571b68c65441c115151080585d5620130551c80454144541305510130545442140455
  | 5, 0, 1 => 0x1013174544201140520131741441c804057046c10144481326510804c15441c805751080459564201319510806315620c1305520c1614144801305510705f155e20f3055
  | 5, 0, 2 => 0x108040471b3cc394420130e5
  | 6, 0, 0 => 0x72eb4130567041c8045610804c16667046ec305600420c161571b305850671e6cf30561080c1305610806b30567046da305600404c151510804c15967842013056a84201305612904c16869c46c13056
  | 6, 0, 1 => 0xd0420130561122013056101305ce867046f23056904201305610804c151670404c151610804c157610804c150670804c1506704c413056704c01305611b20131767246c131966c13054286704bc13056
  | 6, 0, 2 => 0x7046c16056e84201305670404c179610804f30567046c161760041c8045511b04c5e861382013056704dc133667046c130e610804c175610804c1686004201317571b04c5d067041db0456704a413056
  | 7, 0, 0 => 0x71e11b04c15fa7046c1305700010804c154071b04c15067046c13052ddc11b04f3057704edb04c15dc11b04c17577046c1305a1c07046c13176d1c11b04c15dc9046c130577046c13055ddc11bb4130577046c130541c07042013056
  | 7, 0, 1 => 0x46c1305a19c11b2013057
  | 8, 0, 0 => 0x7046c13056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffebe3d7bf19dd5775ffbbffffffea85ffe22faaaa0550003ffea85ffe22af8f5efc67755dd7feeffff
  | 0, 1 => 0xaf8a007c60015dd7feefffffffaa17ff88b35732fabf7f07055eb86776a2280110000fffaa17ff88beabfd154080
  | 0, 2 => 0xa88a00440003ffea85ffe22faaff4550203bf7f7ffbfffaf8f5efc6777fffffffffff05500baafdfc00157a001dd
  | 0, 3 => 0xaa8f54540203fffffffffffffffffffffffffffff54080faaff47f87c2be3d7bf19dd5770a13bf88bb77b2fbbf7f
  | 0, 4 => 0xfffff55502014897d044080000000000003fffffffffffdf7dfffbffffffffd5ffea25070a103988beabfd154080
  | 0, 5 => 0xfaaff47f87c3ffffd5ffff2faaaa07f8082be3d7bf19ddaa8f547c0743ffffffffea2faaff47ffffc000000abf7f
  | 0, 6 => 0xfffffffffffd4897d0ee1f05775ff910203fffffffffff05500b80783fffffffffffffaaff47f87c3eabfd1fe1f0
  | 0, 7 => 0xffaffeffe7f7fffffffe1f005500b800003febffbf59dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc4ff9e254ec0c3c18608c40330f799abdfffc001ffe00f00000000003ccc00066a000f8f0e7c67300003c600033
  | 0, 1 => 0xf80007c60000cc01866ac40fb0007de8033133278953b030006182313fffc39fffccfc4000625003c03fc000000
  | 0, 2 => 0xfccf08665423ccc001fea00f00f00000003313f278953b0c0f08604423ccffde66af70ff00ffffffc003ffe001ff
  | 0, 3 => 0xf00000003fffc39fffccfff0067ffb13fffffe00000f00ff07f87c03e0019f18c403300019a803f33f279953b
  | 0, 4 => 0xfffff00000000003c00000003b0061dab13ffc3dfffef7cc4cf9e254efffffc1ffe00f070f18398cfc003c000000
  | 0, 5 => 0xf00ff01983c3ffffc1ffff0f000007f80003e3c38608c4000f007c0703ffffffffe00f00ff07ffffc000001fffff
  | 0, 6 => 0xf33ff7ffafdc0003c0660f00330f7800003fffffe66af70ff00f80783c3efc39f7bccf00f007f8703c003c1fe0f0
  | 0, 7 => 0xff8ffe7fe7f3fffffffe1f00ff00f800003fe3ff9f19cc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 15
  | 6 => 24
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffd724d376583f3e6e8e4eaa
  | 5, 0 => 0xd57b1607cad7d69ec082d22db75dce529b23cb4f770b8d62643a8ddd63cce8b25d6f50104764342b3f52085b38baab3a364abc1b2946ec7620f75b69
  | 6, 0 => 0xe29c1ee0ac183182a2b61a268dfae9cd8c0b847c7636a18b6dee3cc76d5d4dc169904ec9597ff8b951b439c44cb6587742c4d8fc429d63243bcc4b8e3b62b1043423d1bf21f40ce01daf03d91acafc520a18d2fd03d6c52b03b732c300b96695
  | 7, 0 => 0xba47a138b749d50aa0e18795992c8d5569904ec962a89ff75d017f5144efaef6448b58423ef2c930
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x140420802828410050108200
  | 5, 0 => 0x10800880000840800590820084004401012408028084100420c52000b21040016420802100710005908200a0a10400c1420802100710020108200
  | 6, 0 => 0x2102000042040000800800010810000004200004204000001080000000000000000000240400000000000108100002102000042040000090800009010000210200000184000009080000000000021020000018400008408000108100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 35 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 3), (19, 3), (7, 5), (7, 6), (15, 11), (27, 11), (15, 13), (15, 14), (78, 14), (19, 17), (19, 18), (23, 21), (23, 22), (27, 25), (27, 26), (31, 29), (31, 30), (94, 30), (71, 67), (83, 67), (71, 69), (71, 70), (78, 70), (78, 74), (79, 75), (91, 75), (78, 76), (79, 77), (83, 81), (83, 82), (87, 85), (87, 86), (94, 86), (91, 89), (91, 90), (94, 90), (94, 92), (95, 93)]
def r1sG : List Nat := [7, 19, 7, 7, 15, 27, 15, 15, 78, 19, 19, 23, 23, 27, 27, 31, 31, 94, 71, 83, 71, 71, 78, 78, 79, 91, 78, 79, 83, 83, 87, 87, 94, 91, 91, 94, 94, 95]
def r2sG : List Nat := [3, 3, 5, 6, 11, 11, 13, 14, 14, 17, 18, 21, 22, 25, 26, 29, 30, 30, 67, 67, 69, 70, 70, 74, 75, 75, 76, 77, 81, 82, 85, 86, 86, 89, 90, 90, 92, 93]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1def408d
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00ffffffff0000000000000000ffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaff00ff000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2668d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0x3f0fc3e1f0fffff80403ff20bfe22e737de6777fffffffff9becf7fbfff0fc20100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f83e1f0fffff00003ff003fe00c731ce6730da3ef55bb896c72a9dfe0f800000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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

namespace S_111
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (15, 13), (45, 13), (15, 14), (78, 14), (39, 35), (39, 37), (45, 37), (39, 38), (45, 41), (47, 43), (45, 44), (108, 44), (47, 46), (110, 46), (71, 67), (71, 69), (71, 70), (78, 70), (78, 74), (79, 75), (78, 76), (108, 76), (79, 77), (109, 77), (103, 99), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (108, 104), (109, 105), (110, 106), (111, 107)]
def r1sG : List Nat := [7, 7, 7, 15, 15, 45, 15, 78, 39, 39, 45, 39, 45, 47, 45, 108, 47, 110, 71, 71, 71, 78, 78, 79, 78, 108, 79, 109, 103, 108, 103, 109, 103, 110, 108, 109, 110, 111]
def r2sG : List Nat := [3, 5, 6, 11, 13, 13, 14, 14, 35, 37, 37, 38, 41, 43, 44, 44, 46, 46, 67, 69, 70, 70, 74, 75, 76, 76, 77, 77, 99, 100, 101, 101, 102, 102, 104, 105, 106, 107]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe80ffc83eafe3f4f8ffffffffff355ff2bdfa77275fdffffffe8080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc03c0fc3f0f80fbcef3bdb310f729cda37230dcefffffc0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33333333333333330000000000000000, 44, 108)] (by decide +kernel) (by decide +kernel) low_61

namespace S_126
def pairsG : List (Nat × Nat) := [(78, 14), (60, 28), (62, 30), (94, 30), (60, 44), (108, 44), (62, 46), (110, 46), (60, 52), (62, 54), (60, 56), (62, 58), (78, 70), (78, 74), (78, 76), (108, 76), (94, 86), (94, 90), (94, 92), (124, 92), (108, 100), (110, 102), (108, 104), (110, 106), (124, 116), (126, 118), (124, 120), (126, 122)]
def r1sG : List Nat := [78, 60, 62, 94, 60, 108, 62, 110, 60, 62, 60, 62, 78, 78, 78, 108, 94, 94, 94, 124, 108, 110, 108, 110, 124, 126, 124, 126]
def r2sG : List Nat := [14, 28, 30, 30, 44, 44, 46, 46, 52, 54, 56, 58, 70, 74, 76, 76, 86, 90, 92, 92, 100, 102, 104, 106, 116, 118, 120, 122]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [139081745829390]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbfe287be
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154015401540154015401540154015402828282828282828282828282828282855555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000140014001400140014001400140014002222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23d486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff88ff6f0f0f5efffffffaa77acdffff0a9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcceecff33dd3ffff00ff0f0f0f0e00cc0ffaa33acdffff000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (19, 3), (7, 5), (7, 6), (15, 11), (27, 11), (15, 13), (45, 13), (15, 14), (78, 14), (19, 17), (19, 18), (23, 21), (23, 22), (27, 25), (57, 25), (27, 26), (60, 28), (31, 29), (61, 29), (31, 30), (62, 30), (94, 30), (39, 35), (51, 35), (39, 37), (45, 37), (39, 38), (45, 41), (57, 41), (47, 43), (59, 43), (45, 44), (60, 44), (108, 44), (47, 46), (62, 46), (110, 46), (51, 49), (57, 49), (51, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (57, 56), (60, 56), (59, 58), (62, 58), (71, 67), (83, 67), (71, 69), (71, 70), (78, 70), (78, 74), (79, 75), (91, 75), (78, 76), (108, 76), (79, 77), (109, 77), (83, 81), (83, 82), (87, 85), (87, 86), (94, 86), (91, 89), (121, 89), (91, 90), (94, 90), (94, 92), (124, 92), (95, 93), (125, 93), (103, 99), (115, 99), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (108, 104), (109, 105), (121, 105), (110, 106), (111, 107), (123, 107), (115, 113), (121, 113), (115, 114), (124, 116), (119, 117), (125, 117), (119, 118), (126, 118), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [7, 19, 7, 7, 15, 27, 15, 45, 15, 78, 19, 19, 23, 23, 27, 57, 27, 60, 31, 61, 31, 62, 94, 39, 51, 39, 45, 39, 45, 57, 47, 59, 45, 60, 108, 47, 62, 110, 51, 57, 51, 60, 55, 61, 55, 62, 57, 60, 59, 62, 71, 83, 71, 71, 78, 78, 79, 91, 78, 108, 79, 109, 83, 83, 87, 87, 94, 91, 121, 91, 94, 94, 124, 95, 125, 103, 115, 108, 103, 109, 103, 110, 108, 109, 121, 110, 111, 123, 115, 121, 115, 124, 119, 125, 119, 126, 121, 124, 123, 126]
def r2sG : List Nat := [3, 3, 5, 6, 11, 11, 13, 13, 14, 14, 17, 18, 21, 22, 25, 25, 26, 28, 29, 29, 30, 30, 30, 35, 35, 37, 37, 38, 41, 41, 43, 43, 44, 44, 44, 46, 46, 46, 49, 49, 50, 52, 53, 53, 54, 54, 56, 56, 58, 58, 67, 67, 69, 70, 70, 74, 75, 75, 76, 76, 77, 77, 81, 82, 85, 86, 86, 89, 89, 90, 90, 92, 92, 93, 93, 99, 99, 100, 101, 101, 102, 102, 104, 105, 105, 106, 107, 107, 113, 113, 114, 116, 117, 117, 118, 118, 120, 120, 122, 122]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 115
  | 7 => 733
  | 8 => 497
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf1b97170dbf98ea6379e58cc
  | 6, 0 => 0x7334eee97331b6796e95811f6cb782bb6c96fe996a682dc069a60c4e69a21bd7681f28436574f5426476afec630493855e5ba72b5e0cd01e5cb52d155bf6487b591270ca4c3d43a44ab601c34a219f0047cd9aac46f0fd44447235e743d7dab4409b6ba83d73abe13cdbb3c73c7aaa553c5539893b97bf3030d6b87e2f9c7af22d1b446e2ca01f9a2c0753bf29e15c9d283daa1225f6bfc125f06eca2577b3ed2235c8fe2161238420fd15d5205d1dac1edfed001d94dbde1b6994e91a785afe19ea619419688094187c914c17f6bf5a169883ad13b13bef133958aa10be24800a3659ea0927a94607f15784073003f4023cb44901571e6000f294f500303a4a
  | 6, 1 => 0xfed3f6a6fbd40522fadaf3c7fa969835f8939967f6ad61fff201211eecebaefeeb8dd65fe9e7ab8de704dad0e32f37b8dc435649dbadddecdb774cafda34963dd89a9b8fd5146e50d0e6dc88c8d700e7c4e53436c2eca9b4c04adf53bea0fda8be96c201bdadfb72b6d6140ab67cd0d2b3d276a7b065a63aac65b500ab6c18dca13c44ae9dc5038d98392fea97ec637e94065b9f92bcd88a8cf978fa8cdb9e198bf576e8887d42da885a35f6864e40e983e862f5817046577ebb9ab77d1a2bd37c09b46c78ecd4ce77dc5ba4
  | 7, 0 => 0x189dd8f118386f321827dd8517f36915166030cc164c7bca1648597a160187df15f90cac15568145153fddbe152fb4ee152b014d146ac20b1373583512d4184f12942db31225f8b41217d218114ef7811121d6d51105d42e1090d4930fb9238b0faae4700eee0ab80eccf1400eb4685e0e150fb00dba4b770d6fc8200d3120af0cfefdb80cf5ee880cd661dd0c7135af0c5fedb60bfe39940b93d92c0b54e87e0af3449f0ac438320a35e04f09ec8617097f32020932ec6308ec67830863fbfc07b4a9cb07a04024073a9fcc073479ae06d8ae0406a4cf6106702c4b065e0f1505b16ddb04107b1402f1115b02a8b174025d31940249834b0203915201c0a2e7
  | 7, 1 => 0x2aec0b4e2a9d14172a64bbd62a23f4e029e7786d2977411829689b0729410d6e29118cb728e7344628ab0abf2899f5ac287b3a16279a93582771ba3f275e829b26f60a9426bde4b62690563325b8ea7e254d36b0252bac0a24b20196249ed592247db3ba23f4142323bc22c322646c6f224f0a2c21b0ac8821615dea20f4b5dc20b904b81f9882701f4567e91ec5cdd51ec295651e99ebb21e853d0e1e54eed61e28302b1e0e51b91d9019571d5360ef1c5e9a9f1c463f541c3b05ca1c1b4f211bf5e1041be51b771bbca6341b7574581ae869901a6f3a201a64ce491a48036e199a189d1974aa801957443619352012191c53a8190ee44f190a30ae19011df9
  | 7, 2 => 0x3d6d90453d5c3d6f3d57ec1e3d46296d3cabcc2d3bfe44923bdd40a63afb50a63a87e91e3a6dfa2b3a5d83a83a4e22753a22559e39ef957239924728398c0966397d0e0e3972c01e395d73d239529d4538ef14a4386d33a4384523993816df63380b670e37dbbf0e378655d436dc3d4e368252be367e3a473648cb9a3643263d35c7f31935001e8d34b36ef2347febe23437b00233fc8fad33a2557d335a973e328181fc32699c3931df1fd5314a67ef30f9a466301fda2b30004b782fa1bc442f91b0f82f8e3f632f7941e12f2ce4cc2ec9316b2ea2529b2e2af0ab2dc3e1b02d9f5eaf2cc663a72c76e7bc2c5edd722c211c172ba9d5592b8f499a2b1141ad
  | 7, 3 => 0x55cf86e7556ef3b3551ed2a554cbee23547db12e53e2c52953be1ef953ba0d83534e5063530176fa524136d651d60f3151be5d17519206525143c95d50be51d0508af9a8501468924fdeef984f4815b24ed12e224e6690584e26fee24e26092e4deb8f024d9f7b7d4d0d4c4c4d005ddb4ccd239a4cbe08404c63eec04bd794d14ba4d2aa4b4903c74afd84554ac9823c4991c11b48c7cd434898db16486aead9483dd3214831d79c47c9ec2247c2e0ae472c79c246bb3b534490c7e9446f2023446036eb44046dfa43eeb5a24386065c432f07b1420d3704413538524131d7c840cb0ceb407c8821400fab323fdd73f33f0028873df43b073dcec4d33da1925e
  | 7, 4 => 0x6e7d88a06e3170506e295eb96df643806de910696de45cc86d416b106cc268496c8a5b1b6c3955c36bdbbe3f6b4a48576b41f6b46ac0348c6a31dc946a27a0ed6a1c891469fa57be69c3c05a6937a9b768e6710468afb55267daed8f67c039f367a3644467864cbb676080546629239b65a1aa9e64e4a61b647e4f7463d116366341eb6462f9466b62e9a1cf6284f4e462636f9760780fe75f9523c05eb618ab5e2745f25e0a8f7e5da43b845d81b6995d3e28165cc9d68f5c6f7e7f5c2d20195bf685265bf3cfaa5af6fac45ae63bb05a6aa0d559485807593f69f957bfedd65795859a578c9520578796bb5717cb6357070c4f56fee7b256cf2e8f55e5f96d
  | 7, 5 => 0x8389776d83631c42835a6a958328b1c483289b248319bd6783134f6282af60f181f99a1681704657813648db80ca7f8f80b0623380980f6f809218de8007af927f7740317f5dbb5e7f496bc37f480f877e738c597dc6b32f7d9d1b4f7d58310d7cf9b6de7c674eb07b4e4f277aad0ea97a78805a79fa29a779e783ce7959983a793f964278c7fc71785591a8784384be77a1ec97779190027784e28e775649b5773e988977322ee876e5fd0376ba1dcf7684d74775fe789e75e5f458759330d275904a587570a54973ec8ea573a42ebe7334eee97318b35072fd9c95725cb801721c273a71d572e1716b5821712541947122f83a7014f6927001187e6fc758ec
  | 7, 6 => 0x99ffa31e999572f6995bc4f1993a630598640f4297f187de97ed28079778b84d955296eb94b7a00d93da54a193c53f1392ac29d292a8f0ed9250cf149236698992165aca91e934f291b13f589185352090faa97290f1ec0990de160990db2ffb9041d0df8fa5c91d8f9568fc8ed7b53c8e923ad28e4a8ecf8e112fb38deb1aab8da15e9c8c384a368bdc0dc58bc699bc8b22f7b48b1a20ba8af201d28a9595e789e4be1f89da4aa78916932e88db1f0e885af1e188358115881f9cfd87e64047875bae1687082b9b86d7a60086d07f6f868e905286815118853763cd85325e8684da77928496e31e8494ef12848f9194846f8e67842b7a7b83d55b4e8395fa12
  | 7, 7 => 0xb1845d69b15d7dc9b1225d74b11e3baab11cd10cb0b018fbb07fffe4b07dc9feb07990e8afdf39f1afd126deafc067caafa095e0af44ccefaf209550af03fbbaae536968ae46bcf3adcf8617adc0bf04ac9d4b7eac941813ac8373e1ac52b293ac34a959abd232e4aafa63baaa3beeb7a8984b13a89574a1a75ee906a75b9515a72663dfa5ce3509a5c41861a454e127a4497af1a40dcb03a33907a8a2d4b0bba29e7d11a1c4a359a17cfcbda12ecd69a08de753a0801229a06a4b90a0537a37a04db9989facc10b9f5a71269f3147899f2be9f79ef5815a9ebf4db09eb96a409df28d6e9d1992669cc42ee09c744ad69b71c68f9b64706c9b641de09a5a1d33
  | 7, 8 => 0xc89102e4c861f688c7846e85c6af9efbc639282cc60fcc60c60939eac5d9fc4ec5a2b8e4c5321d89c4f95f80c4715530c45af3f8c3e3d4c8c32a6d77c2d5e48fc2d18c7bc1ef4465c18604b2c1609695c1384c06c1275bc5c07bc497c05055f7c04eeaa5c047c27ebfc77b96bf245ce1bf153675beb96fc0be7e4f6bbe1895fcbdcf4317bda6d551bd816734bd3adb21bd166e26bba6b01abba2aeeabb5f80babb555d47ba23614bb9aea48ab99cdd83b8635686b846c6edb82b3bc2b8160f6db730d39fb7156339b67bc19cb5ceec85b58c4533b57b861fb55bb435b3823670b3121ee2b30b0eafb2de4f3db2da7db1b27eb4c0b24d02d7b1caa347b1a43039
  | 7, 9 => 0xdca3a57fdc9f5b07dc8699b5db4c28afdb3caf0fdb2d59dedae8fa02da7d8061da4d867dda23aeafd9788f89d969bdaed8c02ba6d88cbc69d85bfd9ed83456f0d802c73ed7c3d499d7b888aed664b981d5f4d95dd5dac71ad58a8fbcd5723b89d4e71ac7d46da0e1d42cda16d40d082cd3e51f19d3b13f3bd3a10dfcd316e6c8d2d5ee1fd2c617f7d2a0df49d1ab605bd163e895d09b85f1d090a10ad0563805d04f8df4cfc1de9bcee1f6a9ce8cb071ce7c4248ce59e5b8ce4fd9a5ce2a00c4ce0f6a86cd88a925ccfe52ceccf20270cc8a7b41cc6abd50cc6544b9cbae7dbdcb02c748cad582b5cac0a033caaf67a4ca9be243ca70cbecc9e8694bc952a32e
  | 7, 10 => 0xf52da651f4dc82a0f49e48d2f405ac07f3e928d1f3d57e77f390bebff35e7998f35013a3f2f3079af2967310f2467e6df1fdc921f189779af0b3b958f0af8180f0a2ede2f00314d3efdeddb0ee587d50ee090659edd6913fed4b5bdbec5b0c38eba35667eb1c1147eaf3ab7deae5d354ea9f905bea653816ea3b138cea2dcb4ae9e49872e97b99cce87bdcd7e806f20be7e61875e74256dbe7289e1ce69c1567e651a75de6036a68e5f53b92e52a800ee514bc35e4fdb2bbe4d4099de485ba91e30a9fcfe2e25028e190c684e188cc0de182e072e168fa23e16874dae1518b0ee123dac1e10d3132e0277a65ddf1c139ddf0bf48ddbde593dd749ccbdd2a8be4
  | 7, 11 => 0xfff26507ffd52eb8ffcfb59fff7ee44bfedec560fdc43424fcb7da38fc699d43fc5978d2fc45edc6fbaa49f4fb763187fb3a3c78fae8c4a6fab290fcfa6b5027fa0eb0fff9deadd5f9d0eff8f923a70bf8ff485ef8d8aad7f88a6de2f878033ef7aedcd5f778a92bf75b0d17f74c6068f55246ce
  | 8, 0 => 0x1d62658a1d29cf891cb620801b7a5e6c1b5837d81b23c1681afe2ed51a69146e1a64ce4919adf71319532120194af0fa19056fde18d249fc180f4c4a177b98cd168f19c116511378159d845c14e4c63814a557e0137f559c1365c6e613172ba712d340b412afea6012034bf411aa665d10fb98ac100673930fd78a7a0f0eb80d0e0815b50d82bce40d3268a60c5d09e50b0609310ab35a530a7b81a90a1fa6d609de22d109d68ccf08f35af208e88cc907fa4b25078c230207601098074f5184072f7f9a06d3b6a9069910f804cc466d04c0635403b7b653039fa6b5030b9f2e02c61e3b029f3d03012c952500ddf2a300cfb35b0028e6e600274461002734cd
  | 8, 1 => 0x455186bb454ab35b44df8fea44a1f9124273a13c4210a9cf416b83fa40fbaa5140bb7374404f1c0b3d5b38783c82caf53c1a0eb13c0edef13b6409d33ac240543a93fdb63a2319be394fb8b4392c4c5d379bce5137839df33688c797357fa9023517af453415ef4933c66001333a7a1732f7a62632a656e6321af5983194b8c5316461b030f8a76830f503c12f91b0f82ee480802e5ad0f42c07c3d52b7606152b1fd4852a709c152a2fc9032a134ad929cf964b29c146902946da27292cd5a027c5066527921455263c19f425b8ea7e258b0893254a64ef24582c842406283b22a83ace22646c6f214e365b211ed8781f598dcd1ec5cdd51e3e88b51dedaf2f
  | 8, 2 => 0x66a00faf66849277661c891c65a3f96a658d4dec6589e6d0657e3cb1653f8376648b31c76322c2e6623d59bb61c4ca0961aab76f615fcb7160f9e00960de9ed760c1d61d602335375fe8db155faa0f485f4393855f42f66a5f0070025ec4e5225e33b91b5df314645d5d45e55ccd19515c99a7b05c09abb45ad971495abc8ed05ab1743c58d9d417583b584c57897d1856f6dacc56e4d518562090c755cccda354faa4b6547a381d52d9dbb352c7434050b290c54fb656414f3dc68f4f23b3f54f0792e54ea4dd984cbc900b4c976bcf4c197ce34b8bd0864b7de2204a46c8134982a83a48c49ed048812873479eb2bf4747e7a8466ebc01465b3de5462e36a1
  | 8, 3 => 0x84be5e83848e733984833e2e84554d61831e33548315e72a8245fc6c81f3a59081a96b4a80761e008059a252800a23d07e66cd0b7e29b6107d5434c97c64df8a7be06ce07b4b0c7d7b0689127ae5581c7a72d5957a4a86af79eed83c79eac4a4796de2c7781b5a2d776da1b87703944876517f1f763302ef76104223757c98e97506df3b7433b9e773f2d57473ed845973c806ee739aba4d723112c2711983c970c409cc709007b36ff842d26fe334a96ea32dac6def1a866ddf9bf86dc9ac696d9071996ce1db266ccba2d86c6fb5386c5c61f96c3fb0cc6c21c35c6bdfc9916b6945db6aad1ab569be7a4869a020e9696c7d4d686b79bd67fd978d67c38335
  | 8, 4 => 0xa6132c8fa5fc1e2aa5bb94fba391f60ba2dc573ea1227608a0953c5ea0580e3aa02f27bea011c4b79ff9d4939fdffdca9fa8003b9f665d639e6b37349d7dd3be9d5ec7469d5b548d9d4346a79d1ccf2c9af4a6149ac5a49b9a6fb1559a24df7599a889eb9980045f98c4220c98a02c33988a940b984cf6ba971b78fa971576b396bfd52d95f6170295beaa369575775e9415222e924c0e4491b13f58916cbbed9132947790bb5efa9016997d8f7e85b78dd20ff78d8d8c8c8d7d2b808cf9d90f8bf9ac1f8b46ae338b313f378af104c38abc432d8a59084f89cdffe48978759b891d8b73890870db882cc92986c9d4be8679d8ee863e8dca863dcb3485096e75
  | 8, 5 => 0xc78ef939c6d9260ec5c05a0ac577fa23c5734682c423cc4ac401c7bcc3c94e1ec397ce49c35c2706c31a71ffc1c7c6d9c01f313fbffa6377bf64b0b0bf153675bf043721be91cc00be9151c1be46a967be3cff8dbe33af47be309d07bdb80d55bd9dfabbbcb2b5c1bc61b383bb73ec4ebaf6b536ba7e2584ba6412eaba5dd02cb969bc70b917cd8fb91526ddb806f20db7fcef00b6b87180b6ad522db5f3d32ab4cd11d0b458c049b38bd90ab36f1e86b3294770b2840b19b0ede802afe6373aafb0ccd5af22ab5caedf1bd4adb40031ac6a2aeaac0707d9ac03c689ab8343f3aaab0016a920f00ca8d2b317a850758ba82ec5e4a8249728a7d6ccb2a7a3524c
  | 8, 6 => 0xe646e807e61bc707e60659a2e5b9d19ce5b3348ae5039f0ae4ee52bee48b24f7e47ff537e444d4e2e39c45fae2b31bb3e2b1e16ee26d1c3ae1daa23be1c2d238e1b418c1df752a01df632782df333469df3041e7deea97d0ded08536dcdb46dbdc73032bdc69614cdb1f1e4fda5a1057da3e4308d9d7a6ccd980a4dad92f797bd8bf007fd8a058a1d83ae811d744e4e4d7202886d70629ebd6d9413cd6860126d63dc9fbd5ee8211d57b2f68d5785759d513ef94d4e71ac7d3360f72d303e22ad2ef6187d29025d1d0cad57cd0a04b2ccf7e006acf2bfc21cf23b8d0cf1e1ca8cecd8243ce24560ecd221a8ccbed43b8cb9ed109cb4cccc0caea6e3dc9c5b1c5
  | 8, 7 => 0xff42f187fcb2d280fc959272fc481500fbb7c077fb8c9ad2fb443382f93689f3f9305a69f7705476f6ba45b7f6b1a46cf65a6128f5fca222f589f083f4a87c20f3f7ad9df308b9fff2d80fa1f2d2750bf2721ab8f1ba713ef1551f9cf0fd7c3cf0fa02bdf0c94cbff0a5c57bf00f0daaefced22eef56e089eed3e918ee9ef714ecbf1979ec4689c7ec2c772dec02065ceb9a0147eb6e52dfea37daa7e9c55343e9c11186e98d012ee98519f3e980cfd8e955a311e90c618ae8ed1c5be815afe5e68b6b72
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fddcd7784cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35a31aba40a11191f49222e77085e9baae7be7163e7b9511f56aa615615c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013e1a552c3dd5d1c13d421e4436c21e2330be63352eaf12402a92cbe4227957f715d5932112859ef0120d0f3e11f2fca40f8bd8ba0c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffff0000ffff0000ffff0000ffff0000ff00ff0000000000ff00ff0000000000faaafaaafaaafaaafaaafaaafaaafaaaccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 1 => 0xf0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0aa88aa8888888888aa88aa8888888888ffffffffffffffff0000000000000000ffccffccccccccccff88ff8888888888f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00aa00aa00aa00aa00ffffffff00000000ffffffff00000000
  | 0, 2 => 0x55555555555555555555555555555555f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa88aa88aa88aa88aa88aa88aa88aa88ffffffff00000000ffffaaaa00000000cccccccccccccccc8888888888888888f000f000f000f000f000f000f000f000
  | 0, 3 => 0xfafa0000fafa0000fafa0000fafa0000f0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f0aaaaa0a0aaaaa0a00ff00ff00ff00ff00ff00ff00ff00ff0ffffffffffffffffaaaaaaaaaaaaaaaacccccccccc88cc88cccccccccc88cc88ff000000ff000000ff000000ff000000ffffff00ffffff00aaaaaa00aaaaaa00
  | 0, 4 => 0xfa00fa00fa00fa00fa00fa00fa00fa00fa00f000fa00f000fa00f000fa00f000c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c033333333333333333333333333333333ffff0000ffff0000ffaa0000ffaa0000ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000aaaa0000aaaa0000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 5 => 0xffccffccccccccccffccffccccccccccffaa0000aaaa0000ffaa0000aaaa0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fafafafa00000000fafafafa00000000fffff0f0fffff0f0fffff0f0fffff0f00000ffff0000ffff0000ffff0000ffffff00ff00ff00ff00ff00aa00aa00aa00ff88ff88cc88cc88ff88ff88cc88cc88
  | 0, 6 => 0xffffffff00000000fafafafa00000000f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a000ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff55ff55ff55ff55ffaa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5cc88cc88cc88cc88cc88cc88cc88cc880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 7 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0f00ff00ff00ff00ff00ff00ff00ff00fffffffff00000000ffaaffaa00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffccffccccccccccaa88aa8888888888ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffffff000000000000
  | 0, 8 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffff0000ffff0000fafa0000fafa0000ffaaffaa00000000ffaaffaa00000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00ff00ff00fa00fa00fa00fa00ffaa0000ffaa0000ffaa0000ffaa0000aaaaaaaa55555555aaaaaaaa55555555aa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 9 => 0xff00f000ff00f000ff00f000ff00f000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffff00ff00ff00ff00aa000000aa000000fffff0f000000000fffff0f000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ff00ff00ff00ff000f000f000f000f000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 0, 10 => 0xffffffff00000000aaaaaaaa00000000fafaf0f000000000fafaf0f000000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f000f000f000f000a000a000a000a000ffcc0000cccc0000ffcc0000cccc0000fff0fff0fff0fff0aaa0aaa0aaa0aaa0ff00ff00ff00ff00a000a000a000a000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 0, 11 => 0xaaaa5555aaaa5555aaaa5555aaaa5555fffff0f0fffff0f0ffffa0a0ffffa0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffccffcc00000000ffccffcc00000000ff0000ffff0000ffff0000ffff0000ffc888c888c888c888c888c888c888c888ffffffffff00ff00aaaaaaaaaa00aa00ff00ff00ff00ff00ff00ff00aa00aa00
  | 0, 12 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffaaaa0000aaaa000000000000ffffffff00000000ffffffffffffffffffffffffffaaffaaffaaffaaff0fff0f00000000ff0fff0f00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 0, 13 => 0xffffffffffffffff0f0f00000f0f0000ffffffff00330033ffffffff00330033ffffffffffffffff0f0f0f0f0f0f0f0ffafaf0f0fafaf0f0fafaf0f0fafaf0f0ffaaffaaaaaaaaaaffaaffaaaaaaaaaafff0fff0fff0fff0fff0fff0fff0fff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffff00f000f0ffffffff00f000f0
  | 0, 14 => 0xfafafafafafafafafafafafafafafafaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000ffffff00ffffff00ffffff00ffffff00ffffff0000000000ffffff000000000000000000ffccffcc00000000ffccffccffffffff00ff00ffffffffff00ff00ff0000ffff0000cccc0000ffff0000cccc
  | 0, 15 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffff000000000000ffff000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000000000000055555555ffffffffffaaffaaffaaffaaffaaffaaffaaffaa0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffffffffffffff00f000f000f000f0
  | 1, 0 => 0xff0fff00ff0fff00ff0fff00ff0fffffff0505ffff0505ffff0505ffff0505fffffffff0f0f0f0fffffffff0f0f0f0ffffaaaaffffaaaaffffaaaaffffaaaaff0fff0fff0fff0fff0fff0fff0fff0fff00ff0fff00ff0fff00ff0fff00ff0faaaaaaaa88888888aaaaaaaa88888888ffffffffccccccccffffffffcccccccc
  | 1, 1 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff00f0ffff00f0ffff00f0ffff00f000000000000000005555555555555555fa00fa0000000000fa00fa0000000000ffff0000cccc0000ffff0000cccc0000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ffffffffffffffff00ff00ff00000000
  | 1, 2 => 0x5050f0f05050f0f05050f0f05050f0ffe00fe00fe00fe00fe00fe00fe00fe00333330303333303033333030333330300fff0fff0fff0fff0fff0fff0fff0ffff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e055005500550055005500550055005500ff00ff00f000f000ff00ff00f000f00005050505050505050505050505050505
  | 1, 3 => 0xfa00fa00f000f000fa00fa00f000f00000005555000055550000555500005555ffffffffff00ff00ffffffffff00ff00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffffaaaaaaaa0000000000000000ff00ff0000000000ff00ff00ffaaff00ffaaff00ffaaff00ffaaff000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f
  | 1, 4 => 0xff00fa00ff00fa00ff00fa00ff00fa0000005f5f00005f5f00005f5f00005f5fff00f00000000000ff00f00000000000ffffffffffffffffaa00aa00aa00aa00ffffffff00aa00aaffffffff00aa00aa0000ffaa0000ffaa0000ffaa0000ffaaffffffffffffffffaaffaaffaaffaafffc00fc00fc00fc00fc00fc00fc00fc00
  | 1, 5 => 0xffffffffffffffff0f000f000f000f00cccccfcfcccccfcfcccccfcfcccccfcfffffffffffffffff003300330033003300ff00ff0fff0fff00ff00ff0fff0fffffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa005ff05ff05ff05ff05ff05ff05ff05ff00ff00f000ff00f000ff00f000ff00f0
  | 1, 6 => 0xfff0fff000000000fff0fff0000000000000fafa0000fafa0000fafa0000fafaff00ff00ff00f000ff00ff00ff00f000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffff00000000aaaaaaaaffffffffffffffff000f000f000f000ff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ff00ff00ff00ff00ff00000000000000
  | 1, 7 => 0xfafaaaaafafaaaaafafaaaaafafaaaaaff00ff00ff00ff00aa00aa0000000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaafafaaaaafafaaaaafafaaaaafafff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f00000330033333333330033003333333333fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8
  | 1, 8 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f30f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0f0f0f0f0f0f0f000f000f000f000f0ccccccccccccccccddddddddddddddddcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdffff0055ffff0055ffff0055ffff0055ffffffff000f000fffffffff000f000f
  | 1, 9 => 0xffffffffffffffff0f0f0f0f00000000faf0faf0faf0faf0faf0faf0faf0faf000000f0f00000f0f00000f0f00000f0f00fa00fa00fa00fa00fa00fa00fa00faffffffffffff0000ffffffffffff0000ffffffffffffffffa0a0a0a0a0a0a0a000000000fff0fff000000000fff0fff0fffff000fffff000fffff000fffff000
  | 1, 10 => 0xffffffff000000ffffffffff000000ffffff0000ffff3333ffff0000ffff3333ffff0000fffff0f0ffff0000fffff0f0ffffffffffffffff0505050505050505ffccffccffccffccffccffccffccffccffffffffffffffffffffffffaaaaaaaaffffffffffffffff0000000000ff00ffffffffffffffffff0a0a0a0a0a0a0a0a
  | 1, 11 => 0xafafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00ff00ff00cc00cc00ff00ff00cc00ccffffffffffffffff0000aaaa0000aaaaffffffffccccccccaaaaaaaa888888880000ffff0000aaaa0000ffff0000aaaaff0f0000ff0f0000ff0f0000ff0f0000ffffffffffffffff000000ff000000ff
  | 1, 12 => 0xffffffffffffffff0000000033333333000000000f0f0f0f000000000f0f0f0fff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ff00ff00ee00ee00ff00ff00ee00ee0000000000000000000000ffffffffffff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c33223322332233223322332233223322
  | 1, 13 => 0xf0f0f0f0f0f0f0f0a0a0a0a00000000000ff00ff00f000f000ff00ff00f000f000000000fafafafa00000000fafafafa0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffffffffffffffffafafafafafafafaf000000000000000055ff55ff55ff55ffffff00000f0f0000ffff00000f0f0000ffffffffffffffff000000000f0f0f0f
  | 1, 14 => 0xff000000ff000000ff000000ffffffffffffffffff00aa00aa00aa00aaffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033ffffffffffffffff0fff0fff0fff0fff00ff00ff33ff33ff00ff00ff33ff33ff32323232323232323232323232323232
  | 1, 15 => 0xddddddddccccccccddddddddcccccccc00000000555555550000000055555555000000000000000050505050505050503333333333333333222222222222222200000000ffffff0000000000ffffff0000000000ffaaffaa00000000ffaaffaa55445544554455445544554455445544afaf0f0fafaf0f0fafaf0f0fafaf0f0f
  | 2, 0 => 0xf000f000f000f000f000f000f000fffffffffffffffff0055005500550055ffffffffffffffff00ff000000ff0000ffffffff05050505ffffffff05050505f0f0f0f0f0f0f0f0a0a00000a0a00000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffffffffffffaaaaffffaaaaee00ee00ee00ee00ee00ee00ee00ee00
  | 2, 1 => 0xf000f000f000f000f000f000f000f00ffffffff00000f0fffffffff00000f0fffffffffffffffff00000f0f00000f0fffccffccffccffccaa88aa88aa88aa88ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f000000000000ffcc0000ffcc0000ffcc0000ffccfffffffffffffffffafafafafafafafa
  | 2, 2 => 0x5555ffff5555fffff0fff0f0f0fff0f0f0fff0f0f0fff0f0ccddccddccddccddccddccddccddccdd55555555444444445555555544444444aabbaabbaabbaabbaabbaabbaabbaabb00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 2, 3 => 0xff00ff0000000000ff00fff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffff0000ffff5555ffff0000ffff5555ffffffffffffffffffffaaaaaaaaaaaaff00ff00ff00cc00ff00ff00ff00cc0055555050555550505555505055555050ffffffff00ff0000ffffffff00ff0000
  | 2, 4 => 0xffffffffffffffff0303030303030303fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ffaaffaaff00ff00ffaaffaaaaffaaffaaffaaffaaffaaffaaffaaff00000000000000005500550055005500ff00ff00fa00fa00ff00ff00fa00fa00ffffffff00550055ffffffff00550055fffffffff000f000fffffffff000f000
  | 2, 5 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f000aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0fffff0000ffff0000ffff0000aaaa0000f0f0f0f0f000f000f0f0f0f0f000f000ff00ff00ff33ff33ff00ff00ff33ff3300ff00ff0000000000ff00ff00000000
  | 2, 6 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333fafafafaaaaaaaaafafafafaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00ff05ff05ff05ff05ff05ff05ff05ff0500000000000000005f5f5f5f5f5f5f5ff0f0f0f0f0f0f0f0a000a000a000a000000000000000ffff000000000000ffff
  | 2, 7 => 0xaaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceeccf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 2, 8 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffff000000ffffffffff000000ffffccccffffccccffffccccffffccccffffff00ffff0000ffffff00ffff0000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffcceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 9 => 0xffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa0000000033333333000000003333333300000000aaaaaaaa00000000aaaaaaaaffffccccccccccccffffcccccccccccc
  | 2, 10 => 0xccffccffccffccffccffccffccffccff0000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffccffccffffffffffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0
  | 2, 11 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 2, 12 => 0xffffaaaaffff0000ffffaaaaffff0000fffffafafffffafafffffafafffffafaff00aa00ff00aa00ff00aa00ff00aa00fffffffffafafafafffffffffafafafaff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0f0f00000f0f0f0f0f0f0000000330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfccccc
  | 2, 13 => 0xffaaffaaff00ff00ffaaffaaff00ff0011111111111111111111111111111111eeeeeeeecccccccceeeeeeeeccccccccfffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0fffffffff0f00000fffffffff0f0000050505050505050505050505050505050ffffffffffffff00ffffffffffffff00
  | 2, 14 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff00ff000000ff00ff00ff000000fffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffeeeeeeeeeeeeeeeeffffeeeeffffeeeeffffeeeeffffeeeeececececececececececececececececfff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00
  | 2, 15 => 0xffffffffaaaa0000ffffffffaaaa000055555555000000005555555500000000fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000fff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10180b0502541007030040aa040180802005
  | 6, 0, 0 => 0x408c160105025808030582812116040881601050858082005804140d60401c3e0105001810070f004141d604010020a0e0358080c0382c360a60200c161a050358101905804141860200c16010485d808070b0041415604010280109835824040382c141160200c200105001808070183c1c0d6
  | 6, 0, 1 => 0x200c16310d8298082f0182c14096040100e01190358080318828600d6178b80e0b05035810040383c1c0d60407c4e0116835808071600414006040ac0e06008298061400828540d604010520b00829810041402c140d60200c28010d82981004138040a0d6040104c2505035808030582812246
  | 6, 0, 2 => 0x40107c01050358083d05804140960202c620a1a835808071e004140d60200c040116835808070182c143b61d00c2001050358722f0382c140d6040e00e0b00815808071b80414006040100e360082980814008286a0d60200c283105035808030580414346040101601198358060b18828540d6
  | 6, 0, 3 => 0x200c280105035808030082812306040104e4716835810040382c143b62100c16310503580803080fc140d6020e0880b0082981007230041400602114163120035808030102c021b604010880b098358100421804140062100c2801050358080705804820d60401028312003581019080fc140d6
  | 6, 0, 4 => 0x413c3c3f050358080b00828123561c9101601050358100727004140d62681c1601050358080305804144c62581c3c3f050358100425004140960200c2001028358080300828604960200c163105035810420a004800d60200c020a2403580803058c4800d60182c020a048a981019080040a0d6
  | 6, 0, 5 => 0x216016010515d808072b094140d60200c280a12035808032a804140d60200c16310b8358080305804145460401ca001050858084505804140962981c060f050358104f0f0040a0d60200c28010b83581004080041452604010280105025808030580414516040100e5005045810041380414006
  | 6, 0, 6 => 0x20a0060b05035810041102c1411604010880b07035810040102c02096041780e0b05045808072e80414576021702801050358105b05804140d6040100e0200801810530383c140d6041081601050258080305804144960200c165a05035808030580414596020bc061405035808440182c1c0d6
  | 6, 0, 7 => 0x100705804be0d60201c5847168358100417850140d6
  | 7, 0, 0 => 0x40100e1b0509060e080201c160105149c08070182c620a06b820086c13004140d7020bcd607058281ae080201c360a088c1c100435040142406b820080734804260d7340100e0b008281ae080202c142433999c10041781c161706b92c0807058042e0d70201c160105194c8e080218c160105025c086203804143006b820c20b00828c00d7
  | 7, 0, 1 => 0x401c1676009d41ae082f01c16010d829ce8730c82c020a06b8100e0b00828e40d70401c161b0504454e710201c16010b835c10040086c14303338200e0b00828e00d7040100e01050c0dee08020bc161005035c100705090602a06b82084070a004140d7370100e0b008281ae080201c020a1819dc080705804146d323810b80b00828cc0d7
  | 7, 0, 2 => 0x40100e0b00828f6e080202c200109835c10042782c021706b82016010d828cc2a70200c2001050b41ae080201c040b0086dc102b038787e0a06b8100e0305804146570401c3e0b008b41ae080382c020a338a9c087a0182c142406b820080700828f20d7040041430330a81ae080202c020a331e1c10070586c14241538100e033b8045a0d7
  | 7, 0, 3 => 0x4010440b0086c14e044180c020a18035c10420382c620a06b820088205804140d70201c0217181901ae080387c164705035c08070182c020a36b820080700a04600d7040100e101f8281ae452101c160105035d00080201c161306b92c080705828480d7040e80e0b050901ae08021fc020a3f035c080305850020a06b810fa073e004140d7
  | 7, 0, 4 => 0x4281c2c01050a81ae420382c020a32035c100705805022a06b820080b00828cc8870401016010521c1ae80020e00e0b00829c10041382c020a06b8210c0705804140d70201c16010d85cc8e850201c2c010d829c10041782c146606b8210807009d4600d7040100e6c128281ae4b0202c020a33035c103a05804146606b820e81900828600d7
  | 7, 0, 5 => 0x40101601099981ae084581c16010d829ce20405804146733382008070a004140d7040100e010502460e080201c16470b835ce2040382c142406b820084405805020d70201c060f008281ae042e01c160109835c080705804148d3238104e8c05804140d70422c0e01050c01ae8a1c81c160144835c10740c82c021b05381c16010b8a8c80d7
  | 7, 0, 6 => 0x201c060b0086c2ee8a0201c168912035c1004039f0021b053820089105804140d7040100e0116a401ae04038b0164705035c108b2202c020a06b820084f05828480d70401c16010502454e080201d1e0105035c0807018042e3006b9c4080b00828cc0d7042380e0b008281ae080201c0217368c1c24040382c021b0538105e7a0182c140d7
  | 7, 0, 7 => 0x201c060b008291ae8a0202c028933035c10040380414001838200807058292a0d70200c1601052501ae070182c021715035c100403a4c020a06b9080e0305804140d70401cf801050a81ae0403828483032035c100403804144806b8200807058fc2e0d70401070070082860e080201c163120035d14042202c020a06b810060b0085d240d7
  | 7, 0, 8 => 0x201c1601052681ae044c80c160105035c100403804143024b820087a05900480d70200c16100086c14e0705828482a32035c100403804149806b8200807008292e0d70201c16010519cc8e0400828606632035c102b03878020506b820089605804140d70201c161b05090c8e0802110f80105035c080308004143006b8100e0b0d82822647
  | 7, 0, 9 => 0x2170f40b008281ae080202c8e0a33035c102b03878021b0538200e0b009d53c0d7040100e0a121b460e080201cd80a12035d3a0401804143006b82008074e004140d7058041466151901ae080201c160a4d891c100403840020506b80c161000828540d7021101616008281ae080382c020a000a9c080b0086c1466323a1408910b004140d7
  | 7, 0, 10 => 0x201c060b0d82848e040182c021b05025d3a0305804142a06b8200e0b00829440d70408c0e0b0086c14e040380c161b05045c10040382c02a10538200801051b4606670200d400b008281ae08021b0020a33035c10040382c020a263a74080305804360a7040113e0b008281ae4b0213c160105035c100405804149b3338100e0305090600d7
  | 7, 0, 11 => 0x3a0641601051901ae040182c021b05199ce6040382c021706b820080b00829520d7040101601052a01ae070182c142415035c10045382c020a06b8100e0305804146770401c1601052981ae040382c028132035c100401850020a06b8109ea505804140d70200c020a181981ae080201c160a52091c08070182c020e06ba8c080b00828cc0d7
  | 7, 0, 12 => 0x40101617121981ae085581c16010b835c10040383c020a06ba00720705804140d70201c160105024c8e044882c2c0105035c10070f804143006b82008070580414ad74581c1601051901ae080202c020a56035c10ab039a4020a06b80c160105198540d704010163f051981ae045500c160105035c10040580414a4333a100e0b009d4c80d7
  | 7, 0, 13 => 0x20bc0e030586c14e08039a4020a15035d08070182c027506b9d0061905804140d7040100eb1008281ae080201cd2010d829c10040182c620a06b8105e0701828600d7040100eb00580414e080201c1601052bdc08070182c028106b8100e7c00828c80d7040100e0b570281ae08020bcf40b05035c0807058042e3506b8200e1f05804360a7
  | 7, 0, 14 => 0x201c060b0082812e04038b0020a18035ce6040382c142406b8203e2705804140d70201c160105000c8e080382c020a5b035d16070182c020a06b8bc0e0305828540d7040116a0b008281ae0401ad0160105035c080705804146459b92c0807058fc140d7040100e0b00828a2e080201c1601052c9c080b08004143506b821560b08004140d7
  | 7, 0, 15 => 0x38b01601050a81ae080201c16015e035c0807019f0020a06b820720705804360a7022dc0e0b0086c14e08022ec160105035ce60405804146606b82008ba05804140d70201c580b0086c14e040380c160a5c835c10040382c020a5c38200844058042e0d71794c0e03058281ae081c81c020a18035c08b703804143006b8105e440182c140d7
  | 7, 1, 0 => 0x40100e140085c1ae086081c160105035c080b008286a6606b820080b00814cc0d7042ac1601051981ae680202c020a33035d80040382c020a06b971560705804140d7040104e0b0085c1ae081581d7e0105035c10040382c020a5f38100e0b050906a0d7040100e0b028901aeb70382c020a15035c10040382c02bd06b8ac0e1e00828c80d7
  | 7, 1, 1 => 0x1581c061e008281ae5c0382c020a15035c10044882c021706b82016010519ccc2a704010d4100086c14e042e01c16010d829ce204058042e6606b82008070580414c47020b04e0b008281ae080201c16c30d829c10040382d840a06b820086a00829280d7021700e01050c01ae0802004143033999c10042782c7e0a06b8100e030580414007
  | 7, 1, 2 => 0x40104e0b050901ae04039a4020a32035c10040382c145708b820080763804140d7258100e0b008141ae080201c020a63035c10073b87c022d06b8b80e0305804140d7041f40e0b1f8281ae043d00c020a18035c08450382c021706b8200e010d828602a70387c1601051901ae0835040020a15035c100403b14020a06b820560413804140d7
  | 7, 1, 3 => 0x40100e14050901ae08020bc0e0a18035d967d0382c021706b82008070582994247258100e01050c01ae081d01c020a18035cf40305804142a06b8100e0b0085d340d70201c1601053241ae0864064160105035c100403954020a06b8100e3705804360a7020f40e0b0086c14e043d00c16010d829c10040382c621706b82008070580414547
  | 7, 1, 4 => 0x40119c10008281ae0802244160a12035c102f0382c142a06b92c0e0b00828540d7000100614008281ac0803878020a66835c0e030f82c020a06b820081400828cc0d738810160a121981ae080202c020a65199c10041781c161b053810060205804140d7258100e0b0086c14e085581c160109835c10040580414cc06b811060305804140d7
  | 7, 1, 5 => 0x40100e0b0085cdae080201c160a5c835c10042782c020506b82008d30a004140d7690100e0b00828aee080201c160105345c102f2981c160a06b8100e0334804140d7388100e01050c01ae080201c020a18341c100403804143067b8100e77160045a0d7040105e44058281ae390382c020a32035c108e05804146606b82008070084c600d7
  | 7, 1, 6 => 0x450100e01448c01ae082f01c160105001c080705828489a06b82008070580414d876b8100e0b008281ae042282c020a33035c108b0382c028106b820084f00828600d73881c1601050a81ae086b01c160105035c100705804262a06bb540e0b00828c80d7388100e0b0086c14e043d00c280105035c08450382c142406b82008070580414d47
  | 7, 1, 7 => 0x41f40e0b008141ae080202c020a6e835c72070182c020a06b8200e0b0082854dc70202c020a332681ae080201c16010536dc104f05804142a06b82008073b8b4480d70401c1601053681ae000200c1631050358080b00828ce66323821b20700828600d7659f40e0b050901ae080202c620a33035c10042782c021b0538105e070183c140d7
  | 7, 1, 8 => 0x38041430151901ae080201c160105125c102b1c01c1601053820082605804140d704010ee01169981ae080201c020a70835c10040382c1465123a280e0b00a24540d70201c021b050c0c8e080201c160a70035c1004039f0028106bb2cfa0b00828cc0d704010b00b0086c14e080201c160105165c100403805bede06b810d41000828c80d7
  | 7, 1, 9 => 0x41e81601200a81ae082101c16010b835c100405805420a333820080705828486d7040100e010526c60e080201c160105055c108b039f0020a06b81c16010d828546470201c161600a041ae080201c8e0a18035c100405804146533382008e305804140d7021e81601050d41ae043d00c163105035c10040382c020a713820087a00900600d7
  | 7, 1, 10 => 0x40100e0b00829cee080200c160105025c080305804146606b820080205804800d70201c2c01053981ae043500c200105035c100705804149b153820084305804360a74581c1616008281ae080202c020a36999c10070591c142a06b8200807058fc0a0d70200c16010519ccce08022a8200105035c10047282c020a06b820080772004140d7
  | 7, 1, 11 => 0x201c1601099901ae080382c7e0a15035c10040382c020a75382008070b890600d70401c16010529054e070182c021b050a9c10041382c8e0a06b8200e4605804360a7043a40e01050c01ae0701804143015035c1004038fc143006b82008070580414e870401c020a368c054e080201c020a520c1c740705804146406b8100e030086c14307
  | 7, 1, 12 => 0x40100e1e0082800e3a0380c160105035c10040382c141146b820080705b0c148d704010320b0082812e080382c2e2415035c10420382c142406b8100e0b00829da0d7040100e0b0085ccee08020042e3033035c10040380414ec06b82008070586c2e247020bc0e03058381ae080201c161b0885dc100403805d60a183820087a0a004800d7
  | 7, 1, 13 => 0x40100e5d0086c14e08020bc0e0f05035c087a2282c024006b821ea0700829e80d704010160105234cce087981c160105035c10040382c020a79382016010b998540d7041081601051981ae042782c020a32035c10040580414f106b820080705829e00d7040100e0b00829dee080202c020a77035c10040382c148d123820080b0086c2e667
  | 7, 1, 14 => 0x3981c1601050a81ae040382c8e0a32035c10d50382c020a06b820e819058042e0d7040641601053dc1ae043e910160105035c100403840020a003810f40b00900c80d704010160105199ece730201c16010d829d0a0403858021706b9e8840305804140d7398100e01050c01ae08021e8163120035c100403928021b0538100e0305804260d7
  | 7, 1, 15 => 0x40100e0b0d829f8e0403804146d18191c080736004146406b8211607058042e0d70201c1601053ec1ae04039b0ac0105035c1004039dc8e2d06b8100e0b00829f40d7040100e0b05090cee080201c16017c835c080700828603506b820080700814600d7040101424181981ae085581c020a18035c08032782c020a06b820080700be0140d7
  | 7, 2, 0 => 0x401c320b1f8281ae040382c020a52191c11010201c160a08b810060b80004140d70382c020a1a8a81ae080382c020515035c100b05090cc2a06b82008070580412177040100e0b7f85c1ae040382c021b050d5c08070580512fe06b820080b0d82848667042ac0e0b0086c14e080202c020a33311c10040586c141133382008070580414fd7
  | 7, 2, 1 => 0x40100e500086c14e040382c2e2432035d0a0403858142406b82008380382c02177040108801050c01ae080201c160600829c08070182c8e0a06b820080b00828cd0570401016100082812e080201c1601051e1c087a0182c024006bc10080705804140d7040100e0b0082a06e040382c7e0a32035c090201840020a06b82008073e0042e0d7
  | 7, 2, 2 => 0x41101601050a81ae0802040020a83835c080b0085ccc6406ba14081600828cc0d7040105e07058381ae080202c028133035c10840382cea2406b820084405804360a70200c16100085c1ae083a064160a12035c10040382c020a83382008070580400177021e8060b008281ae040380c020a368c1c0807019b0020a06b820561908004140d7
  | 7, 2, 3 => 0x409c1601050a81ae9d0200c16010b835c108b05804146606b82008070082994307040ac0e1e0085c1ae080209c16010d829c10040382c14091238200e0b0082a120d70201c060b1f8281ae080201c2c0105001c10040382c140908b8100e030580414a470421016013a9981ae080201e100105001c10040382c020a0c3820082700828600d7
  | 7, 2, 4 => 0x3881016010d828cce080220c020a87835e1c040382c020a06b8200e1400828540d7158100610008281ae080382c020a650a9c10040382c020a86b9c4080705804146770201c060b0b8901ae7102004143033035c00040182c020a04b020080705804150c7041e8840b009001ae080201c28010d829c1004058041409333c2c08070082a140d7
  | 7, 2, 5 => 0x200c1610050901ae080201c16018a035c084503804143006b8200807058280024704011220b0086c14e080201c160a00045ce20b00828cc2a06b820080705806260d70200c1601054481ae08020e00e0b05091c0803058042e6606b82056073b004140d704010f801051981af110200c160105035c100408004151006b820089100828600d7
  | 7, 2, 6 => 0x201c020a182681ae080201c16010545dc10048b004146606b822020705804142170401c3e0b0085c1ae042281c16010d829c1004058041400333820080718828600d7040109e0b008281ae080201c171505035c0807058040a6406b810160a12198c80d7042441601050a81aeab0382c020a32035c10041c02c020a3338200e19058040a0d7
  | 7, 2, 7 => 0x659f40e0b0086c14e0815878020a33035c0e2c0f82c020a06bc60080b00828cc0d70201c16010d82934e080382c620a15035d3a040182c142406b82008d32202c140d7040100e690085c1ae080201cee0105001c080305804147e06bb2cfa0700828600d7040ac0e1e050901ae8a020bc0e0b05035c8a0705804142a06b820080705804141d7
  | 7, 2, 8 => 0x401c161e008141ae080201e3c0105035c10040382c020a8eb8100e03058040a0d7021101601051901ae040182c142433035c111c0382c020a06b82236040382c020a70401cee01168a81aeab0380c160105035c10048d02c020a06b820090208004140d7040100e010519460e0705804142a4d035c10040382c031906b8105e070182c2e0d7
  | 7, 2, 9 => 0x200c1601920281ae08021dc4e0116835c10070f82c142406b82008070580415237040100e14188281ae041382c020a32035c10040382c020a1a3820092205804140d7040e40e0b0085c1ae045b81c16010b835e42040382c020a06bc80080305804140d7021140e14008281ae041780c161005035c08071602c021706b810060b0082a3e0d7
  | 7, 2, 10 => 0x40100e01050c15ee081d01c200105035ca6070182c020a06b9c4080b0082a500d7021700e69008281ae045b82c200105035c10040382c020a93b8203e0b00828cc0d70201c2801051901ae040382c020a65191c100493040020a06b8124a0b00828c80d71592c0e1e008281ae710200c160105035c100705804146d153810060b00829240d7
  | 7, 2, 11 => 0x40100e010d85c60e08024b0160105035c08031382c020a06b822560705804360a704010d4100085c1ae040182e540105035c082f0182c146606b8200807010045a0d7021140e0b188281ae080201c160175829c089105804146406b820092905804140d7021700e0b0085c1ae080202c021733999c100434804146606b820080b00902240d7
  | 7, 2, 12 => 0x401c16010d85c54e082101c16010d829c080705804152e06b820564f0f004140d70201c1631051901ae042e02c200105035c100403804148d1838100e030a004140d7040e40e0b050901ae045b81c160a12035c08070182c020a6538200e010b8c0540d7041080e01050c01ae04038b0160a12035c10043d02c020a04b820080b00c925a0d7
  | 7, 2, 13 => 0x11220305804140d70201cee01169901ae08024cc160105035c10040382c020a9938200e0b008291a2a7040100e0b0082a62e081c82c020a33035c08b705804146606b9f40e0b0082a600d7021e8060b0085c1ae04352dc200105035c100403cbc020a06b810580b00828cc0d7
  | 8, 0, 0 => 0x20080b05090cc0d700021560705804140d70401c16010505c540d83a0100e0305804140d8040100e7700828600d8040100e0b9c004140d84e8100e0b00828c80d8040126e0705804140d8040100e0b0082a6c0d8400200807058042e0d8040100f3505804140d8040100e010505c600d8044d0080705804140d804010fa07058042e0d8040101601050c0cc0d8001cc080705804140d7
  | 8, 0, 1 => 0x428100e0b0b004140d8040100e0b00b7c140d8040100e0b9f004140d8040127a0705804140d80401c1601050aa780d8450100e0b00828c80d80401cee0b00828540d80201c160105198c80d8040100f3b05804140d8040100e0b9d004140d8042100807058042e0d80201c060b08004140d8040100e7705804360a8040100e0b9c804140d8000100e0b008286a0d7000200807058040a0d7
  | 8, 0, 2 => 0x4010fa0b00828cc0d804010f40705804360a8a20100e0305804140d8040100e0b00829cc0d800020084405804140d7040100f4305804140d8024080e0305804140d804010f40700828600d804010ee2705804140d804010fa0705828480d804508080705804140d804010174100828cc0d84e8100e0305804140d80234c0e0b00828c80d8a0020080705804140d80401c1601050aa7e0d8
  | 8, 0, 3 => 0x234c0e0305804140d8040100e0b0082a0e0d8040100e0205804140d804210080705828480d804011060705804140d8040100e0b3e004140d8045140807058042e0d8158100e0b00828c80d800020082705804140d7040100e0b00829fc0d8040ac0e1905804140d8040100e7f05804140d840020080b00828cc0d8041e80e0b00828540d8450100e0305804140d80201c060b00828cc0d8
  | 8, 0, 4 => 0x158100e0305804140d865820080705804360a804320080705804140d800020089105804140d704010f4070a004140d80201c16010505cc80d865820080700828600d8040100e0105224600d8040100e0ba3804140d8001c4080b00828cc0d704010c60705804360a8a3020080705804140d804210080b00828cc0d80002008070a004140d70002008070580414ca785820080700828600d8
  | 8, 0, 5 => 0x4514080b00828cc0d80032cfa0705804140d7021e88a0705804140d8000100e0b00829340d7428200807058042e0d8040100f4d00828600d804012980705804140d80452c080705804140d8040100e0b0082a940d80201c160105192920d8000108a0705804140d7658200e0b00828540d804520080705804140d80401c160105224540d8040ac0e0b0f004140d80201cee0b00828c80d8
  | 8, 0, 6 => 0x40100e01050b4600d8040100e0b00828ce6680201c1601051929c0d804012040705804140d8040100e0b008299a0d8021e80e0b00828c80d80201c067705804140d80002008070580414657040100e0b0085cc80d80401e9a0b00828540d804010f407058c4140d869020080705804360a80002008073b8045a0d70201c060b008282e0d8040100e0b0085c540d8040100f4d05804360a8
  | 8, 0, 7 => 0x40100e0ba9804140d842820080b00828cc0d8021e80e0305804140d8040100e0b05090540d8040100e03058042e0d8a9020080705804140d842820080705828480d8040100f5100828600d8a8020080705804140d80401c1601050b4540d8040100e0b34804140d804010d40708004140d8040100e0b0082a1e0d800020080705804146d704510080705804140d8040129e0705804140d8
  | 8, 0, 8 => 0x20840705804140d7040100e0b00829200d800020080705804361770401c1601050aaac0d8040100f5505804140d8040100e01051d4600d804010160105198c80d804010060b08004140d80002008070085c600d7658100e0b00828c80d804010160105198540d8040100e0b05090c80d8040100e0b0082a600d8aa020080705804140d8021ac0e0305804140d8040124c0705804140d8
  | 8, 0, 9 => 0x40100e4f05804140d804010060b00828cc0d8040100e0b0086c1430804010320b08004140d804010d40b08004140d8021a96e0705804140d8658100e0305804140d8041e8840705804140d8040100e0305828480d80401016010519a5a0d804010175700828cc0d80201e9a0b00828c80d800020080705804148d7040100e19058042e0d8000200e0b0085c540d704010d407058042e0d8
  | 8, 0, 10 => 0x20080705804146770201c074d05804140d8000200801050c0cc0d7040100e0b0f0042e0d80002008070586c14247040100f5b05804140d80201c1601050b4c80d8ad020080705804140d80002008070586c14117040100e0b0082ab20d840010fa0705804140d80401016010519a500d804560080705804140d800020080705090600d704010161000828800d80401c1601050c0540d8
  | 8, 0, 11 => 0x40100e0b00829ee0d8040100f4100828600d804010320b00828cc0d800020160105198540d7040100e0b05100480d804010d40b00828cc0d804184080705804140d804010f40705804800d804574080705804140d800020080b0086c14667040100e1905828480d8000200e0b05090540d704010d40705828480d8040100e0b80004140d8040100e0b0086c14218ae020080705804140d8
  | 8, 0, 12 => 0x20080705805020d704010fe0b00828cc0d8040100e0b0082ac20d8040100f6005804140d80201c060b008285a0d80401c174100828540d804010d60705804140d8040100e0b080042e0d804010fa0700828600d80457c080705804140d8040100e0ba0804360a80401c1601050aabc0d804010160105100cc0d8043d4080700828600d8040100e0b3b004140d8041d00807058042e0d8
  | 8, 0, 13 => 0x40100f6305804140d804210080700828600d84e8200807058042e0d800021160705804140d7040100e01050c1e80d8400200e0b00828540d8040100e0b0f028480d840020080705804360a800021080705804ea0d700020e81905804140d70201c1601051d4c80d8040100e0bb1004140d804010fa0705804360a8000100e0b0085cc80d740020080700828600d80021408070b004140d7
  | 8, 0, 14 => 0x40100e0b0082a240d8000100e03058042e0d7450200807058042e0d80002008073e004140d7040100e0b0085ccc0d8041d0080705828480d8042100e0b00828540d888820080705804140d80201c1601050c0c80d8040ac080708004140d804210080705804360a8b2020080705804140d8000200807058041409740020084405804140d804010161e00828cc0d885820080705804140d8
  | 8, 0, 15 => 0x40100e0b00828da308040100e0b0b0042e0d8040100e6c05804140d800010160105198c80d700010060b08004140d745020720705804140d804010161000828cc0d80002008070580414007040100f6505804140d8000100e0b05090c80d704011a607058042e0d80002008380382c020a7040100e0b08028480d8041d0080b00828cc0d80201c060b00828ea0d804011a60734804140d8
  | 8, 1, 0 => 0x45140e0b00828540d84002008d30382c140d800274080305804140d70201c174100828c80d8040ac0807058042e0d84e820080b00828cc0d8040100e0b0086c1457804514080705804360a804598080705804140d80002056070f004140d704011a60b08004140d80201c060b00828600d84e820080705828480d804514080700828600d804010f40305804140d8040100e0b00828fc0d8
  | 8, 1, 1 => 0x4011a60b00828cc0d838820080705804140d8040100e0b00829240d8040100e0b00c90140d80234cb80705804140d8400100e0b00828c80d800010060b00828cc0d745020080b00828cc0d80401cee1f05804140d890020080705804140d8040100e0b0082a3e0d8040100e0b008293c0d8000100e0305828480d745020080705828480d80459c080705804140d8040100e0b05090cc0d8
  | 8, 1, 2 => 0x42820080705804360a8040100e01050c0540d8040ac080705828480d800020080734804140d704010161600828cc0d8b5020080705804140d8040100e4405804140d842820080700828600d8040100e0b0082ad20d8040100e77058042e0d8000200e1f05804140d7420100e0b00828c80d8040100e0ba8804140d80201c060ba0804140d8b4020080705804140d8040100e0b0b028480d8
  | 8, 1, 3 => 0x401c1601050a8c80d8420100e0305804140d8040ac08073b804140d8040100e0b0086c14648045b0080705804140d8040ac080b00828cc0d8040100e0b0086c142a8040100e01050c0c80d8040100e2705804140d80201cee2c05804140d8000105e070182c140d7428200e0b00828540d8400100e0305804140d8040100e0b95004140d8040100e0b0082aac0d80201c160105192d60d8
  | 8, 1, 4 => 0x40100e0b0082adc0d81592c080705804140d8040100e0bb6804140d8040100e0300828600d804011a60705804260d8040100e7705828480d80401016010505ccc0d8040100e9105804140d8a28100e0b00828c80d800020720705804140d7000116e0705804140d7040e8080705804140d8388100e0b00828cc0d8040100e0b0505c480d804010f407058042e0d8000100e2c05804140d7
  | 8, 1, 5 => 0x20bc0e0305804140d8658200807058042e0d804184080b00828cc0d8a28100e0305804140d80002008070086c1430700020086a08004140d704012e20705804140d8040100e016f828600d800010b80705804140d700020080b00828ce66742820089105804140d80401c060b00828540d8045c0080705804140d804012de0705804140d8040100e0305804360a804010ee0b00828cc0d8
  | 8, 1, 6 => 0x40100e0b0a004140d8040ac084f05804140d8428100e0b00828c80d8040100e0105100600d804010f40b00828cc0d8040100e0bb9004140d8040100e1905804360a8000200e0b0086c142a704010d40705804360a8040100e10008285a0d804010160105198c00d8040100e0b0082abc0d8040100e1900828600d8000200e01050c0540d704010d40700828600d804010f40705828480d8
  | 8, 1, 7 => 0x40100e01050c2140d83a1cc080705804140d800020082f0382c140d70012c080705804140d700020740705804140d704011a67a05804140d80401c160105100540d804011060700828600d80201c160105191340d8045cc080705804140d8040100f4d058042e0d80201c1601050a8c80d8041a80e0b00828540d8043d4080705804140d8040100e0b0086c148d800010f40305804140d7
  | 8, 1, 8 => 0x40100e0b0085d240d8040ad080705804140d8040100ece05804140d8040100e0b0082ad60d865820080b00828cc0d804010160105224cc0d80201c060b00828540d840020080705805020d8001c4080705804140d7040100e0b0f004360a800020080705804260d7428100e0305804140d865820080705828480d8040100e0b05224480d8040100e1e00828600d8040acfa0705804140d8
  | 8, 1, 9 => 0x41d00e0b00828540d804010160105198fc0d840228080705804140d8ba820080705804140d8040100e1000828600d800228080705805120d7040100e0b0085ed20d804404080705804360a8041d0080705804360a8040100e0bba004360a840021160705804140d8040100e0b00829280d8040ac0807058fc140d800020084f05804140d7040100e77058045a0d8041d0080700828600d8
  | 8, 1, 10 => 0x40100f7605804140d800020087a05804800d70201c320b00828c80d84e820080700828600d8040105e0705804140d80001c1601050a8c80d7021a80e0b00828c80d80401c161000828540d84002008073e004140d8000100e0b0086c1464704011320705804140d8040100e0b08004360a8040100e01050c1bc0d8040100e770591c140d8040129a0b00828cc0d8000100e01050c0c80d7
  | 8, 1, 11 => 0x45020080700828600d80434d560705804140d8045dc080705804140d8040101601050b4cc0d8040100e01050c0cc0d8040100e0b0086c140984e8200e0b00828540d8040100e01050c21e0d800020080700828da30700020080736004140d7040100ea005804140d80201c160105100c80d800020080705804149b74e820080705804360a8040100e0b050b4480d8400100e0b0b004140d8
  | 8, 1, 12 => 0x1c060b00828540d7021a80e0305804140d8450200e0b00828540d804011a60700828600d80401c160105198540d80002008070580414a47000100e0305804360a7040100e0b0085c600d838820080b00828cc0d804011540705804140d845020080705804360a804012f20705804140d804010160192028cc0d8040100e0b0086c14668bc020080705804140d8000100e0300828600d7
  | 8, 1, 13 => 0x40100e0b0b004360a8be020080705804140d8040100e0b051d4480d8040100e0b0085ef60d8040100f0805804360a80434c0e0b00828540d8040100ebf05804140d8040ac0807058040a0d80002008070585c480d7040100e0b0086c140080201c060b00828800d8040100e1600828600d80201c161e00828c80d804011a60705804360a804012f40705804140d80201c061905804140d8
  | 8, 1, 14 => 0x201c060b0f004140d8bf020080705804140d8040100e0b05090600d8040ac0e0b00828540d80201c161000828c80d8040100e0ba08042e0d8040ac080705804360a8040100eb405804140d83a0100e0b00828c80d8040100e0b00829340d8040101601051d4cc0d8041d00e1905804140d8040ac080700828600d80401c161600828540d800020080b0085ccc0d7040100e0b0085efa0d8
  | 8, 1, 15 => 0x40100e0bab804140d8
  | 9, 0, 0 => 0x4011a60705804140d8000100e0305804140d745020080705804140d8040100e0b00828cc0d84e820080705804140d8000100e0b00828c80d7040100e0b08004140d8041d0080705804140d8040100e0b0f004140d8040100e0b00828800d8040100e1905804140d8000200e0b00828540d704010d40705804140d800020080705804360a700020080700828600d7040100e0305804140d8
  | 9, 0, 1 => 0x4010fa0705804140d8040100e0ba0804140d800020080b00828cc0d700020080705828480d7040100e0b00828600d8040100e0b00828ea0d8000200807058042e0d7040100e0b008285a0d8040100f4d05804140d865820080705804140d8040100e0b00829120d804010f40705804140d8040100e7705804140d8040100e0b008282e0d8040ac080705804140d8040100e0b0b004140d8
  | 9, 0, 2 => 0x40100e0b00828c80d8040100e0b00828540d842820080705804140d804514080705804140d804210080705804140d840020080705804140d8
  | 10, 0, 0 => 0x20080705804140d7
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
  | 0, 0 => 0xfaafea7fc3fc3eabff47fc3f0af86fefc73df6be36006a0200577d9de3bf33d5dc9ff9dfdfffff9017ffc20bffd2a17ffc22faafea5102803eabff42a8080fffffffffffffffffffffffffcd5e35aefd7ff3578cbf57f7faf86fefc73df41c2d5edc33dd
  | 0, 1 => 0xaf86fefc73df6be3f5efe33dd577d9de3bf33d5dc9ff9dfdffffffffffffffc002400400200fffffffffffffffffffffffffaf86fefc73df6be3f5efe33dd577d9de3bf33d5dc9ff9dfdfffaafea7fc3fc148adf45dc3f0ffffffd102803ffffffaa8080
  | 0, 2 => 0xa882621c40cc2a23600620200af86fed002802be3f5eaa0080fffffffd73df55dedffdcb3ddaf86fefc73df6be3f5efe33dd577d9de3bf33d5dc9ff9dfdffffffffd102803ffffffaa8080cd5e35aefd7fd1568cbd57f7faa86ea7c43dc2aa3f547e03d0
  | 0, 3 => 0xfff9017ffc20bffd2a17ffc22af80007c70002be12007e3000ffffffffffffd5dedffddffff55291483b02355480aa81f02dffffffffffffd5dedffddffffcd5e35aefd7ff3578cbf57f7ffaa9007fc0203ea92a07fc020ffffeb7ffffc95dedf55dfff2
  | 0, 4 => 0xfaafea7fc3fc3eabff47fc3f0faafea7fc3fc3eabff47fc3f0cd5e35aefd7ff3578cbf57f7f32a1ca5102800ca87340a8080fff9017ffc20bffd2a17ffc22faafea7fc3fc3eabff47fc3f0fff9017ffc2095dc0a15dfc22faafea513e83feabff42abc8f
  | 0, 5 => 0xffffffffffffffffffffffffffff90173bc20bffd2a13ffc2207049ce0331341c095e9c31ddffffffd102803ffffffaa8080fffffffffffffffffffffffff0006fe8003df4002d5e8003ddfaafea7fc3fc3eabff47fc3f0fffffffffffffffffffffffff
  | 0, 6 => 0xffffffd102803ffffffaa8080af86fefc73df6be3f5efe33dd055015aefd7fc15400bd57f7f055015803c03eb7520ba23c0f522d8863833014889f41dc1f007049ce0331341c095e9c31ddcd5e35aefd7ff3578cbf57f7f507901038c20941c0a101cc22
  | 0, 7 => 0xcd5e35aefd7ff3578cbf57f7faad6eb7c4fdcaab7f557e0fd2ffffffd102803ffffffaa8080af86fed28ea0abe3f5eab4ca2ffffffffffffd5dedffddfffffffd9dffff33fffdbfffffdfffff90173bc20bffd2a13ffc22ffffffffffffffff6a16a8200
  | 0, 8 => 0xcd5e35aefd7ff3578cbf57f7ffff9017ffc20bffd2a17ffc22ffffffd102803ffffffaa8080faafea7fc3fc3eabff47fc3f0faafea7fc3fc3eabff47fc3f0fff9017ffc20bffd2a17ffc22577d9dcd424c15dc9ffc88280522d8863833014889f41dc1f0
  | 0, 9 => 0xfaafea7fc3fc3eabff47fc3f0af80007c70002be12007e3000fff90151015f7ffd2a12a835dfaafea7fc3fc148a4a05dc220ffffffd102803ffffffaa8080af86fefc73df6be3f5efe33ddfaafea7fc3fc140a4a041c220507901038c20941c0a101cc22
  | 0, 10 => 0xffffffd1028015dedff888080ffffffd102803ffffffaa8080af86fefc73df6be3f5efe33ddaa86ea7c43dc0082d545c03d0fff9017ffc20bffd2a17ffc22ffaffefff3ff55cadfeddf3fdfaafea7fc3fc0082d545c03d0af86fefc73df6be3f5efe33dd
  | 0, 11 => 0x577b6363bcec95de4a11dfe22fffffffffffffffffffffffffaf86fefc73df6be3f5efe33ddffffffd102803ffffffaa8080faa914ffc0237ea92aaffc02dcd5e35aefd7ff3578cbf57f7fffffffffc3fc15dedffddc3f0faafea7fc3fc3eabff47fc3f0
  | 0, 12 => 0xffffffffffffc15640bc03e0f055015803c03c15400b803c0fffffffffffffd5de4a15dfe220000002efd7fc000000557f7fffffffffffffffffffffffffffaffeb5102803ebfff52a8080fff915fffc23fffd2abfffc2f055001003c008154001003c02
  | 0, 13 => 0xffffffffffffd41e4a141ce22ffffffd102803ffffffaa8080ffffffffffffd41e4a141ce22ffffffffffffffffffffffffffffffff3bfb3fffffffbffdffffaffefff3ff7febffefff3fdaf86fefc73df6be3f5efe33ddffffffd132837ffffffaab08d
  | 0, 14 => 0xfffffffffffffffffffffffffaf849cfc73136be1b5efe31dd57790163bc2095dc0a11dfc22ffffeb7ffffcbfffff57ffff2ffffeb5102803fffff52a80800000002efd7fc000000557f7fffffffd13e83fffffffaabc8f0006fe8003df4002d5e8003dd
  | 0, 15 => 0xafd6fffc7fdfebf7f5ffe3fdf050014803003414000a80300dfff9015100003ffd2a12a8000af86fefc73df6be3f5efe33dd0000000000002a21200377d7ffffffffffffffffffffffffff507901038c20941c0a101cc22ffffffffffffc14240ac0320d
  | 1, 0 => 0x55015803c03c15400b803c0ffff9017ffc20bffd2a17ffc22fffffffd73df7fffffffeb3ddfffd9dffff33fffdbfffffdfffaffeb7fcffcbebfff57fcff2faafea7fc3fc3eabff47fc3f0577d9de3bf33d5dc9ff9dfdfffffffffffffffffffffffffff
  | 1, 1 => 0xaf86fefc73df6be3f5efe33ddfff915fffc23fffd2abfffc2f0000000000002a21200220000faafea5102803eabff42a8080fff9017ffc20bffd2a17ffc22fffffff3bfb3fffffffbffdff577d9dc1020015dc9ff888080ffffffffffffc15640bc00200
  | 1, 2 => 0xfaafea7fc3fc3eabff47fc3f032a1ca5102800ca87340a808055791583bc23d55c0ab81fc2faf86fefc73df6be3f5efe33dda882621c40cc2a23600620200faafea7d43dc3eabff47e83d00000000000000000000000000
  | 1, 3 => 0xfaafea7d43dc3eabff47e83d00002620000cc0002400000200ffffffffc3fc3ffffffffc3f0af86fefc73df6be3f5efe33ddffffffffffffd5dedffc882800000002ec17c0000000554370ffffeb7ffffcbfffff57ffff2507901038c20941c0a101cc22
  | 1, 4 => 0xfaafea7fc3fc3eabff47fc3f00002620000cc0002400000200faafea5102803eabff42a8080ffffffffffffd48adf45dc3f0ffffffd13e83fffffffaabc8f0006fe8003df4002d5e8003ddffffffffffffd5dedffddffffea8eea7ec3fc3aa3fd47f43f0
  | 1, 5 => 0xffffffffffffd40a4a041c220cd5e35aefd7ff3578cbf57f7fffffffffffffc00240040020005501582bc23c15400b817c2ffff9017ffc20bffd2a17ffc22ffaffefff3ff7febffefff3fd055015803c03c15400b803c0f055015803c03c15400b803c0f
  | 1, 6 => 0xffaffed102803febffeaa80800006fe8003df4002d5e8003ddfaafea7fc3fc3eabff47fc3f0faaf207fc17c3eabae07fc370ffffffffffffc002400557f7fffffffffffffc016401400e02af86fefc73df6be3f5efe33ddfaafea7fc3fc3eab6a06a8200
  | 1, 7 => 0xfffd9dffff33fffdbfffffdfffaafea7fc3fc148adf4488280577d9de3bf33d5dc9ff9dfdff577d9de3bf33d5dc9ff9dfdfffaafea7fc3fc3eabff47fc3f0faafea7d43dc3eabff47e83d00000000000000000000000000efdefffeffffd1d6ddfdd7fff
  | 1, 8 => 0xaf86fefc73df6be3f5efe33dd507901038c20941c0a101cc22af86fefc73df6be3f5efe33ddaf86fefc73df414240ac0320dcd5e35aefd7ffb77acbf77f7fcd5e35aefd7ff3578cbf57f7ffff9017ffc20bffd2a17ffc22ffffffd10e80bffffffaa8c82
  | 1, 9 => 0xffffffffffffd41e4a1408200ffaffefff3ff7febffefff3fd0000000000000000000000000055015803c03c15400b803c0ffffffffffea0bfffffffffca2ffffffffffffc1c2d5edc33dd0000002ef17f400000055737dffffeb7ffffcbfffff57ffff2
  | 1, 10 => 0xffffffd102837ffffffaa808dfff9017ffc20bffd2a17ffc22fff9017ffd7ffffd2a17fff7fffffffffffffc002400400200ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc002400403e0fffffffffffffd41e4a141ce22
  | 1, 11 => 0x577d9de3bf33d5dc9ff9dfdff507901038c20941c0a101cc22055015803c03c15400b803c0fffffffffffffc002d5ec003ddffffffffffffd5dedffddffff0006fe8003934002d5e8001ddfaf9017fcc20bebd2a17fcc22ffffffffffffc00240ac0020d
  | 1, 12 => 0xffffffffffffc002400400200000000028c208000000014c22faafea7fc3fc3eabff47fc3f0af86fefc73df6be3f5efe33ddfaafea7fc3fc3eabff47fc3f0000000000000000095e957dff507901038c20941c0a101cc2232a1ca5102800ca87340a8080
  | 1, 13 => 0xaf86fefc73df41c2d5ec80280055015803003415400b80300d0000002efd7fc000000557f7f507901038c20941c0a101cc22ffffffffffffd5dedffddffff0000000000002b7520ba23c0ffff901538c20bffd2a12bcc22ffffffffffffc002400414e22
  | 1, 14 => 0x14800003400000a80000dffffffffffffc15640bc03e0ffff9017ffc20bffd2a17ffc22507901038c20941c0a101cc22fff9017ffc20bffd2a17ffc22ffffffffffffd55e4abc1fe2f055015803c03c15400b803c0f32a1ca5102800ca87340a8080
  | 1, 15 => 0xedde77befdfffb77ecbf77f7f0000000c404c00000004002000000000000002a2120022000032a1ca51028004885340880800000002efd7c8000000557f720000002efd7fc000000557f7fa882621c40cc2a2360062020057790163bc2095dc0a11dfc22
  | 2, 0 => 0x5001000c008014001000c02ffffffffffffc002400400200ffffffffffffc156401403e02ffffffd102803ffffffaa8080af86fefc73df41c24005c3200ffaffefd73df7febffefeb3ddfffffffffffffffffffffffffda2fa86fc37c368b9f47dc3f0
  | 2, 1 => 0x50290003802014080a001c020ffffffd102803ffffffaa8080ffffffffffffc002400400200ffffffffffffd5dedffddffffffffffd38ea0bffffffabcca2507901010000141c0a10080000006fe8003df4002d5e8003ddfffffffffffffffffffffffff
  | 2, 2 => 0x2a21b5ea201ddafd6fffc7fdfebf7f5ffe3fdfcd5e35aefd7ff3578cbf57f7fa882621c40cc2a23600620200577d9de3bf33d5dc9ff9dfdff0000000000000000000000000fffffffffffffffffffffffff572d9ce3b33355c89fe9df1fd
  | 2, 3 => 0x3c03c000000003c0faf86fefc73df6be3f5efe33dd507901038c20be3d2a123cc22fff9017ffc6cbffd2a17ffe22ffffffffffffffffffffffffffaafea7fc3fc3eabff47fc3f0a882621c40cc2a23600620200ffffffd13e80bffffffaabc82
  | 2, 4 => 0xffffffffffffc40a420408200ffaffefff3ff7febffefff3fdfaafea7ffffffeabff47fffff577d9de3bf33d5dc9ff9dfdff0000000000002a21200220000faafea7fc3fc3eabff47fc3f0ffffffd102803ffffffaa8080fffffffd43dc3fffffffe83d0
  | 2, 5 => 0xaf86fefc73df6be3f5efe33dd0000002efd7fc000000557f7f055015803c03c15400b803c0ffaafea7fcffcbeabff47fcff2fff9017ffc20bffd2a17ffc22af86fefc43dc2be3f5efe03d0faafea7fc3fc3eabff47fc3f0055015800000015400b800000
  | 2, 6 => 0xfffd9dffff33fffdbfffffdff0000ca0002800000514000080fffffff3bfb3fffffffbffdfffffd897fff30bffdbf57ffdf2faafea7fc3fc3eabff47fc3f00000000000003e3d2a123cc22af86fefc73df4082d545c03d000000000015f400000000035d
  | 2, 7 => 0x49c800313400095e8001dddf7f35effd7ff7df8ebfdff7ffffffffffffffffffffffffff0006fe8002800002d5e800080efdefffefffffbf7fdfff7fff8f06bcec735f63c395efc33dddf7fbdefff7ff7df9fffdffffaf86fef033936be3f5ebe31dd
  | 2, 8 => 0xaf8634fc715f6be3a4afe335dffffffffc2a03ffffffffc0a0ffff35fffd7fffffaebffff7fffffeb7ffea0bfffff57ffca2fffffffd73df7fffffffeb3ddfffffffffffffffffffffffffdf7fbdefff7ff7df9fffdfffffffffffffffffffffffffffff
  | 2, 9 => 0xfffffffffffffffffffffffff0000002efc208000000557c22efdefffefffffbf7fdfff7fffffff35fffd7fffffaebffff7ffffffffffffffffffffffffff000000000000000000000000000000022bd33c000000157d7fffff35fffd7fffffaebffff7f
  | 2, 10 => 0xcd5e35aefd7ff3578cbf57f7f0006fe8003df4002d5e8003ddffffffffffffffffffffffffffffffff383b03ffffffbfc1f0af86ea7c73dc2be3f547e33d0fffffffffffffffffffffffffdd7f35affd7ff75f8ebf5ff7ffffffffff3ff7fffffffff3fd
  | 2, 11 => 0xfffffffffffffffffffffffff0006ea0003dc0002d540003d0fffffffffea0bfffffffffca2fffffffffffffffffffffffffefdefffefffffbf7fdfff7fffffffffffffb3ffffffffffdff1021000100000408020008000fffd9df3bf33fffdbffbffdff
  | 2, 12 => 0xfffd9dfffe20bffdbfffffca2ffffffffffffffffffffffffffaad887fc3303ea9bf47fc1f0ffffffffffffffffffffffffffaafea7383b03eabff43fc1f0af86fefc72802be3f5efe30800000000000000000000000000efde35fefd7ffbf7acbff7f7f
  | 2, 13 => 0xffffffffc3fc3ffffffffc3f02080421000800820600020000df7fbdefff7ff7df9fffdfffffffffffffffffffffffffffff0000002c715f400000054335dfffffffd72803fffffffeb080a882621c40cc2a23600620200fffffffffffcbfffffffffff2
  | 2, 14 => 0xfffffffd73df7fffffffeb3ddfaafea7fc2a03eabff47fc0a0ffffffffffffffffffffffffffffffffffffff7dfdfffdffffffffbdffff7fffffbffffffffcf5ebdeeff7ff3d79dffd7fffffaffeffc3fc3febffeffc3f0ffffeb7fc3fc3fffff57fc3f0
  | 2, 15 => 0xfffffff3bea0bffffffbffca2a882621000802a23600220000fffffffffffffffffffffffffa880001c40002a21200620000ffafea7ff3fc3febff47ff3f0ffffffffffffffffffffffffffffffff133937ffffffbeb1dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc07f83f83c03ff07fc3f00f803e7873c703e000000000003300c61970100cc0060cd4c4fff0007ffc003ffc0007ffc00f00fc00000003c03ff0000000033d8df997f1c0cfff7fed7f7cc4e3186683ef3138c9f12b3b0f803e7873c700c00060c10c4
  | 0, 1 => 0xc00300060060303f08702308000d81800030c0000f1800033ffffffffffffc000000000000fc4ff186683efc03ff18000330f803e7873c703e3f0e7e33cc033d8de19731c0cc0f78cd4f7f00fc07f83f800000f00cc0f0ffffff8000003ffffff800000
  | 0, 2 => 0xfcc2721e68ce3f33f08732b080f803e00000003e3f0e000000fffffff873c700cc0f78c10c403000c7813c100c3f067e13c4000d81e18330c0000f18cc0f3ffffff8000003ffc0f7800000cc4e3186683ec0000c18000330000007803c00003f007e03c0
  | 0, 3 => 0xfb00079f40003ec0007ef4000f800078700003e00007e3000fff03e7fffc700cc0060cd4c4ff8ffe07f03f3fe00fe01f03cffffffffffffc0cc0f78cd4f7cc4e31860038f3138c9f10333f000007f80003c000007fc000ffffc07ffff800cc0f00cd4f0
  | 0, 4 => 0xd807983f00003ff07ec3f00000007983c00003f007ec3c00c0030006006030380870230833b1ce7997c10cec7360ed4c4fff0007ffc003ccc0007fd400f00fc07f83f83c000f07fc0f0fff0007ffc0000cc0000cd400f00fc0007c07fc03ff0003c0f
  | 0, 5 => 0xfc4ff186683eff13ff9f12b3bf330006194003ccc0000cd40003000c60130100c00060c10c40fbdbf80000003effff800000fff03e7fffc73ffff0e7fffcc000fff8003ffc003fff8003fff00fc07f83f83c000f00cc0f0f00fc1860038fc03ff1f10333
  | 0, 6 => 0xffffff80000003effff8000000f803e7873c703e00060c10c40ff03fffffffc3fc00fffffff0ff03f807c07fffff0ff33f0f0ccdb261eb3603300f80ce8f8f3424c661b093cd00060d18c4c00e01860038f0038c1f10333f07fc1878c38fc1c0f181cc33
  | 0, 7 => 0xcc40300668063313808712b08007001f80fc0c01ff01fe0fc3ffffff8000003ccfff78000000f803e078c38c3e3f0e01cc33fc4ff186683ec0000f1800033fff00c7fff013ffc0067ffcc4fff0006194003ffc0000cd400fffffffffffffffc000000000
  | 0, 8 => 0xc0c31806036c3038c9f0233bfff0007ffc0003ec0007ef400f33fcd8000003ccfff7800000f00fc00600383c03ff0710330f00fc07f83f80003ff07ec3f0f330007f94003ccc0007fd400033d8d9e68ce00cc0f7f32b08000d8061833000000f00cc0f0
  | 0, 9 => 0xf000007f83c03c03f007fc3c00f8fc1f87038c3e00f1fe3033fff0000003fffffc0000003fff00fc07f83f800000000cc000fff03e0000003ffff0e0000000f803e7873c700c3f067e13c4f00fc07f83f83c000f001c030fcfff387ec3eff3c0f981ec3b
  | 0, 10 => 0xffffff80000000cc0f78000000fb03e00000003eff0e0000000f803e7813c103e3f0e7e13c40000007803c000000000c00c0fc40000668003f10000712800ff8ffe7ff3ff00c00f60cd0f4f00fc07f83f800000000c00c00f803e7873c703e00067e30c4
  | 0, 11 => 0x332726194ce00cff080cd708fff03e7fffc73ffc0067ffcc40f803e7873c703e3f0e0c10c4fc4ff18000003f13ff9800000f0003fff8007fc0000fffc00f000c01800030c0038c1f00333ffffffff83f800cc0f78cc0f0f00fc07f83f83c03ff00cc0f0
  | 0, 12 => 0xffffffffffffc3fc00f803c0f0ff03f807c07c3fc00f803c0fffffffffffffc0cc0000cd4000000007fffffc0000007ffffffffffffffffffccfff7ffd7f7f07fc18000003c1fff1800000fff03ffffc07fffc00ffffc0f0ff000007c0003fc000003c00
  | 0, 13 => 0xfffffffffffffc1c00001cc00ffffff8014013ffffff801404fffffffffffffc1c0f181cc330fb03e79f7c703eff0e7ef7ccf33fcde19731fccfff78cd4f7ff8ffe7ff3ff3fe3ffe7ff3fc0c00307863c60303f087e23c8ffffff8070073ffffff80300c
  | 0, 14 => 0xfbdbff9f7f7c3efffffef7ff0f800c78730103e00067e30c403300061940000cc0000cd400ffffc07ffff83fffff07ffff0ffffc00000003fffff00000000000007febfec0000007febfbffffff807c07fffffff803c0f000fff80003ec003fff80033b
  | 0, 15 => 0xff03ff87fc7c3fff0ffe3fcf0f803e00700703e000e00300cfff0000000003ffc0000000000f803e00600603e3f0e7023080000000000003f33f087ffffff33fcdff97f9fccfff7ffd7f7f07fc1ff9ff9fc1c0f18fdcf7ffffffffffffc3e000e00300c
  | 1, 0 => 0xfffff807c3fc3fc0ff803c3ffff2407ffc083ffc0007ffc00fffffff873c73fffffffe33ccfffd8dffff31fffc0f7fffcf7f07fc1ff8ff8fc1fff1ffcff3f00fc1ff83f8fc03ff1ffc3f3033d8d800030c0cc0f7800033ffffff86683effffffff12b3b
  | 1, 1 => 0xf803e78700603e3f0e7e3308fff03e7ffc073ffc00e7ffc0c0000000000003f33f08732b08000d800000000003ff0000000fff0000668003ffc000712800ffffffe19731fffffff8cd4f7033d8d80000000cc0f7800000ffffffffffffc3fc00f800000
  | 1, 2 => 0xf04fc1860838fc100f1810833c00f807f83f83003ff07fc3f033b00e7997c10cec7060ed4c4ffffff87fc3ffffc0ff81fc3f0f803e60730703e3f0e7c33ccf002401e00c83c03f00730300f00fc07803c03c03ff07e03c0f042400608083c10000010800
  | 1, 3 => 0xd807803c00003ff07e03c00002720000ce0003f08000308ffffffff83f83ffffffffc3f00f800c7873c103e3f067e33c4ffffffffffffc0cc0f78000000000007f83f800000007fc3f0f33fc07f97f83ccfff07fd7f0f3ffcf879c39fcfc0f781dc37
  | 1, 4 => 0xf00d807f83f03c03ff07fc3f0000ff38000fec003ff980033bf000000000003c03f00000000ffffffffffffc0000f00cc0f0ffffff801401fffffff801407000fcd8003f9c003ff78003f7ffffffffffffc3fc0ff8cfcffc00e007e03f83003fc07f03f0
  | 1, 5 => 0xfffffffffffffc000f001c030cc4ff186683ef3138f9f12b3bffffffffffffc0ec0060014040ff03f87fc3fc3fc00f81fc3ffc40007fe8003f100007fe800f30fcc7f93f93cc3ff67fd3f4fff27f867c0ffffc00f813c0f0ff03e007c0703fc00e003c0c
  | 1, 6 => 0xff8ffe0000003fe3ffe000000000dbf8003f7c003fff8003fff00fc07f83c03c03ff07fc3c0f00e007f80383c038c07fc330ffffffffffffc0000000cd4f7ffffffffffffc01c001800c030fb03e7877c703eff0e7e37ccf00fc07f83f83c00000000000
  | 1, 7 => 0xfbd8df9f731c3ec0f7fef4f7f00fc07f83f800000f0000000033d8df997f1c0cc0f78ed4f7033fcde19739c0cc0f78cd4f7f00fc07e03f83c03ff07f03f0f000007803c03c03f007e03c003b00e7997c100ec0060ed4c4cfce3ffe7bffc0c00c78c10f7
  | 1, 8 => 0xf803e79f7c703e3f0e7ef7ccf03fc1878438fc0c0f181c4330f003c7873c703c3f0e7e33cc0f803e7873c703e000e00300ccc4e3186683eff33fc9f32b3bfc4e7186683eff138c9f12b3bfff0327ffc063ffc0087ffc08ffffff800c00fffffff800c03
  | 1, 9 => 0xfffffffffffffc1c0f18000000f8dbe79f3f703e3ffe7ef3fc000fc1800038c0000f18000330fb03f807407c3ec00f80340ffffffffffc003fffffffffc00ffffffffffffc0c00060c10c40000007ff3ff00000007ff3fcfff0007fffc03ffff007fffc0
  | 1, 10 => 0xffffff800007fffffff80000ffff0007fffc13ffc0007ffcc4fff0007fffc73ffc0007fffccfffffffffffffc10000010800fc4ff1ffebfeff13ff9ffebfbfffffffffffffffffff8cd4f7ffffffffffffc000000003c0fffffffffffffc00c0f180c433
  | 1, 11 => 0xf37fcde79f39fcdc0f78ddcf7003d81818430c00c0f180c4330ff03f806806c3fc00f80280bffffffffffffc0000f78000f7ffffff86683ec0cc0f7800033000fff800331c003fff8000f7f070007f8c003c1c0007fcc00ffffffffffffc00000f80000f
  | 1, 12 => 0xffffffffffffc0000000ed4c4000000078c38c00000001cc33f00e007f83f83c03fc07fc3f00f80307873c603e3f087e33c8f00fc06783383c03ff07dc3f00000000000000003ffffffffff07fc1860838fc1c0f18108333331cc7997c10ccc7360ed4c4
  | 1, 13 => 0xf803e7873c700c00060000000ff03f80700703fc00f80300c00000079f7f7c0000007ef7fff04fc1878838fc100f181c833fffffffffffffcdc0f78ddcf70000000000003ffff0ff33f0ffff000078c003ffc00001cc00ffffffffffffc00000001cc33
  | 1, 14 => 0x3f800007c00000f80000fffffffffffffc0cc007801407ffffc1fffc38fffc0f1fffc33f07000078c003c1c00001cc00fff00e7ffc013ffc0067ffc04fffffffffffffffc0ff81fc3f0ff03ff9ffc7c3fc00f8efccf03b18e7997c100ec7360ed4c4
  | 1, 15 => 0xfcce7386683eff33fc9f12b3b0000001e68ce0000000732b080000000000000323f0872230833b1ce7997c100cc0360cd4c40000007ffff800000007ffff00000007f97f9c0000007fd7f7fc42701e68ce3f13f08732b08f37fc1e79c38fcdc0f18ddc33
  | 2, 0 => 0x7001800c00c01c001800c03ffffffffffffc330008002808ffffffffffffc3fc000003c00ffffff8608083ffffff8108000f803e7873c700c00000c1000ff8ffe7873c73fe3ffe7e33ccfffffffffffffffc0f7fffcf7c00f8067833830038f07dc3f0
  | 2, 1 => 0xf00fc00780383c000f001c030ffffff800038fffffff800033ffffffffffffc0000f1800033fc4ff1ffebfec0000f18cc0f3ffffff878c38fffffff81cc33f07fc18000003c1c0f1800000000ff18003fec003ff98003fbffffffffffffc3efffffef7ff
  | 2, 2 => 0x3f33ffff32bff0ff03e787fc703fff0e7e3fccccce3386683ef3338c9f12b3bfcc27206680e3f33f08712b0803bd8fe19731c0ec0f78cd4f70cc0320068060330008002808ffffffff97f9fffffffffd7f7030d8c61933100c00f60cd0f4
  | 2, 3 => 0x7c07c000000003c0f0f803e7863c603e3f0e7e23c8f07fc1878c38ff3fff9f3ef3bfff0007ffcce3ffc0007fff08fffffffffffffffc0f78cd4f7f00fc07f80383c03ff07fc330fcc0321e68c63f33f08732b08ffffff807c003ffffff803c00
  | 2, 4 => 0xffffffffffffcc0c03000c400ff803e7ff3c73fe3f0e7ff3ccf00fc07f97f9fc03ff07fd7f70ffdbfe1ff37c3fc0ff8cfcff0000000000003c03f00730300f00fc07983f03c03ff07ec3f0ffffff8068063ffffff802808fffffff803c03fffffffe03c0
  | 2, 5 => 0xfc03e787bc703f3f0e7e3bcc0000007fffc700000007fffcc03300d801401c0cc007801407f00fc07f8ff8fc03ff07fcff3fff0007ffc003ffc0000cd4000f803e7803c003e3f0e7e03c0f00fc07f97f93c03ff07fd7f40ff03f80000003fc00f800000
  | 2, 6 => 0xf33d8dff9731fccc0f7ffd4f70001ce0003c100007360000c40fbdbfe19731c3effff8cd4f7fffd807fff303ffc0f07ffcf0f04fc07f8bf83c13ff07fcbf00000000000003f3fff9f3ef3b0f803e7873c700000000c00c00000000003ffc0000000003ff
  | 2, 7 => 0xd8d800331c0000f78000f7cf7e31e7fc3ef3df8c9fdff3bffcffffffbfffff3ffffffbff000fff8000000003fff800000cc4e31fe6bfef313fc9ff2bfb0f003c60730703c380e7c33cccc4fb1e7eb3ef3138f9fdebfb0f803e60130103e3f0e0c10c4
  | 2, 8 => 0xf803078700603e38087e3308ffffffff80003ffffffffc000fffe31fffc3effff8c9ffff3bffffc07ffc003fffff07ffc000fbdbff873c703efffffe33ccfffff1fffffeffffff9fffffbcf7fbde7ff3ff3df8fffdffffffffffe7ff3fffffffffdffff
  | 2, 9 => 0xff7ffdffffffffdffffffffff0000007ffc0000000007ffc00cfce3ffe7bfff3f3fcfff3bfffc4e31ffe83eff138c9ffeb3bffffcdfffff9ffffff7fffff70000007997c100000000ed4c4000000619731c0000000cd4f7fffe3186683effff8c9f12b3b
  | 2, 10 => 0xcffe3f867c3ff3ff8cff13f3f00003e0003c70003f0e0003cccfffbffffffff3fffffffffffffffffe183303ffffff8cc0f00f80007873c003e3f007e33c0ffffffffebfefffffffffebfbfc7ff187ec3eff1f8f9f1ef3bfffffffff3ff3fffffffff3fc
  | 2, 11 => 0xfffe3ffffffffffffcfffffff000fc00003f80003ff00003f0fff03e7ffc003ffff0e7ffc00fffffffffc3efffffffffff3bcfce3f86683ef3f3fcff12b3bffffffffff31ffffffffffcf73031c00184000c0c03000c400fffd8de19731fffc0f78cd4f7
  | 2, 12 => 0xfffd8dfffc003ffc0f7fffc00fffdbffffff7ffffffffffffff00d807f83303c000f07fc0f0fffffff9f7f7ffffffffef7fff00fc06183303c03ff00cc0f00f803e78700003e3f0e7e300003b00e00140100ec006001404cfce31fe783ef3f38c9ff3b3b
  | 2, 13 => 0xf33fcdff83f83ccfff7ffc3f03080421800c00c20700020000cf7fbd86683ef3df8fff12b3bfffffe7fffff3fffffe7ffffc0000007873c700000007e33ccfffffff870003fffffffe30000c80321860c60323f08722308fffffffffff83fffffffffff0
  | 2, 14 => 0xfff03e7873c73ffff0e7e33ccf00fc07f80003c03ff07fc000fffffffe7bfffffffffff3bfffffffffffffff3df8fffdffffffffbdffff3fffff8ffffffffcf4e3de67b3ff3d38cffd3bffff8ffe7f83f83fe3ffe7fc3f0ffffc07f83f83fffff07fc3f0
  | 2, 15 => 0xffffffe194003ffffff8cd400fcc2720000003f33f08000000ffffffffffc73ffffffffffccfcc0001e68003f30000732800ff8fc07ff3f83fe3ff07ff3f0ffbffffff7ffffefffffff7ffffffffe013013ffffff8c10c4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 383 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 383 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 383 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 383 then wireAt i else 0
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
  | 5 => 5
  | 6 => 110
  | 7 => 754
  | 8 => 570
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xeb71100bd53d18dcad55f871854888a93b951f31
  | 6, 0 => 0x9cacf43597b8836897193ea09701eef7965048c592496f0e90952a708c52ee2b8bf0fc638a008d0488d7c6218576f1038574577a8294ae9f7e1796bd7cd9904a7910cf7f7603622c753841ca7512d0fe74f72c0f7131eff76ab48bed66d7799066a11a6c66257f91648e1d196242da435fca10c35d1410cb5cbf3f5d5c91189e5a1ebaf955148e2454639ca4501b15a74f30967e4ba70ed04abb074343969dca40bafd49402999ae4000cd713aa4939239a3bab137dbcef5378053da3647f96b34e9753d3415f796325191b92fb6c9ef2c73e3742554cb7b24c50f6a242034cf208a14ee19cfee6c17760bd0119931550dd205c50872b8f4051ffdf1012cd39a
  | 6, 1 => 0xfc6e9814fbaa4129f82302fbf815eaf4f40df1f0ecd88852eacccb9de9233dafe85a39c3e8419df0dc91742fdc3019c2daab9a70da372104d87dd9dad819c559d6d6ab76d4fc1a5bd363ba75d33f4d41d33e578dd015d2b4cd833938cce23a81cac0a033c9a91648c41b00d7c332a38bc11692f1beaa9587bb5b749cbaa01895b6aed3f5b5dfa969b21735a4af6b4eecaf3594e4ae8f8f77ae595bcdabf6b7cfabf2865ea9bebcd8a8d47122a3407e8a9dae35709d161969
  | 7, 0 => 0x12373fbc1231f958122f385d1212276e120d0f3e11b65e7d11783cc310ffd792105286ac101efc051019c3b40fccd50c0fb609380f8bd8ba0e470e660d48885a0c51f0e90c50b1400be2231d0b5aefaf0b1c73410b09dca10a69e8c109a77f17098c5dfb0983d093095659d909380fd408a4efb7086b148a08501e490822b4a30821f78a081e010207ef270a07a686a907986884076010980754c317074f518406f32c2d06e6829306d3b6a906c1b9a90679547205af99e505adbcb60587632c05521b860484cc9b040341580307533202a3fdd3026c8328023408b50220a75201f097fd01bff0f5019b0ddb00ef0bbb00ddacaa00635adc002734cd00241436
  | 7, 1 => 0x2809075c276891f827144a7d26ef8f6226a07b0126284f682547761d251222f224c04e9a24a1ae6b2460eddc23daaaca2398168023283cb8231151c222ee679722b6e41b22776461221fe481219552502194411821758c33211c5a1e20e5525020a3afea206a95232014f6c61ff62ddd1fe298bf1fa05fb21f87ffb41ed7b4ba1ecc99401ebb6f221e2997161dd253aa1da34fa11d6545191cd9d5571cbc460c1c6f07e31bda33fb1a8af6b419f6988819b0e46b19a37236199cc2f1193b6fb019281c4b18a9740017e67a601791d547173e0bcc1720c06616ac9137169401cb15a5632714a557e0146f223712ea5e5612e27198127d75521268587c1242b86c
  | 7, 2 => 0x3e4485aa3e43a00d3e1a552c3e02b9c43dda4dfa3dab0aa53d6446dd3d1f406c3c26095c3c1464d73c0edef13bdb4f3c3a7458cc38876ce5382a078937e546ce375336a036e9b4de36d8b669367e9fd2364414c6351270d73468a50d3465f9fa34577fe533fc6cf83374073f33215d3932cc4e9031bcdfd3319ab089311d981430ed730b30e893b330be6335309b9252305d900f304c1ebc30166e862f1cdf502f0fa6db2f0d0a2c2ef144472ed47f692ecfcbc82eaadba52e50538c2e36586b2e258d8b2df7d7e62d4714432d2626e52cfc51a92bb7946e2b41ce8e2b30777a2b146c892a90604b2a2fc90329a875a9293625f228a985ec2871bbbb286a6f36
  | 7, 3 => 0x588dd5fc57501260568b717455e8acb955d730b655a30f0d554f9bc454d38fa3549072755476faa35465500e543c072f5205269551f23d3a510592174fe7f0b84f95f2914f8a6ae64f7f80cb4f0792e54efcab694ebea1d94e84aa4f4e1cfbd54da15a284d51dbb64d21f0954ce7ac624cd6e1824cafc42b4ca853ad4c30b8a94b2966cb4af02cde4a47ad5a4a0acb1849fa0c0449dd75b749da3a1a497e712948d1af4748a6f85548471d1647690df24764b0df46bd154c45553f88453aa2a2449cab7f43c02be14361a93f4349625443028fb842d1ef4d42aa1d8c428bfec14262d82b41e127b14128b85840f555e2406ff8b64062af31405479233e820acf
  | 7, 4 => 0x6e1219f96dee6d9f6d9071996cda83836ca771dd6c49f5e96ba3b9d16b7def1f6acb82e96a5d6d8d6983ba1369496ed7693f8fff69374aad68e1bd636863a4fe6810395f677801c766ec538866cf6d4966cc67206630f78165cc2a056524d4b4650f26ef64e7d4c564b2fce3645d12ab63e0daa3621c3cdc617e618d617bcd026170885560c1d61d60927ba8607efacb607c51dc6075211c601628c45f7f5aa35f722f0b5f58cc9f5f2df20a5e1180a65e0501665daf1a3d5d9fa2535d0f88c95ca311955c1c1bfd5bc0aead5b6f40065b2b97465acaf7bb5a439e595a32d3795a25d2055a206e6359ea3ab959c7dc1a59c2f26f59b50b9859927b0c59826a4c
  | 7, 5 => 0x840328a083e9d2f583d8973a83c1538f83b5fb2483b3d10982b1280281f3a59081cb20df80fe9dfd80a5fdcd805cd3f8802d20f97fca414b7eea365f7ed02c2d7e01dd267d91a5347d4c2e8a7cfd474b7cde42d27ba6b1a07b72af877b4e07a07ae5581c7ae2b7417aaf6ba47a13782f79ab2fdb78fe9bf578d1c25a78cd18a378ac543d7873196d7791103576517f1f76326f8375f169c575d861e675a260a675275c09748a805b7477b38173ed845973b93c3b73a361e8731b1b1d72b06053723c6b7871f9328571d767d8715ed8267144c58c711e449970ff8aad70bc95de70abd6ca708c04e07086a13e70303bef7029254a6ef9a8326ec382776e21c6c1
  | 7, 6 => 0x9a5ced4f9a552cae99a96ef698ee363e98c4220c98b8596998b4b7cb987e15459805368397acbdb1976f9bd897332a1497143c729613e70b95fee26794b41c9b948a1205943f0d86941fa07893eb18af938c4e499347b7de92fd555e929de29c9271097d91e8810f91b24d659181ceca913362cd8ff38e718ff1716e8fefd2f98fdd8a2e8f9538d68f37f5358f156fc48e00db288de348168d8912f08d86bf6a8d1432788c785ef78c53eb798c2d62ba8bfecba98bc0f1b58b58c5d48b2028188a89fb0789e494cc89a4f14a8822531b87d8f01a87b34bc387acb578867edc2c862db45185d32e1385c7fff085c5752985a3ed95846045eb842ce847840eb8c6
  | 7, 7 => 0xb00c6a26afb30629af8f6a00aea20834addb032bad87244fad59dc9bacdd54c4ac013418abf2865eabea5b09ab2b35feab1a4f76aadc7c67a9c9db72a97aad3aa9597478a920f00ca8e14650a8d2b317a890d603a86871caa8564541a84eb3eaa80d0559a8009a35a7ff7700a7a3524ca73b2015a68b9523a659c14ca6240787a610798ba4d64457a4a713dea46f8489a3af0e4da3a6c9e0a2939595a27ab3e9a20951b7a1a99967a18251f9a13bc272a11191f4a0d8e4b1a000a7f39ff9d4939f36b1a19ec5eda99eb466349e36c5729e2165459dede79d9d279aa99d1ccf2c9c93e72c9c542b6c9c0371299bfd82819b910ec39ae02e349ab5d2bb9a9a9c9d
  | 7, 8 => 0xc320d880c306eabcc2ac82fec2931cfdc284d85dc25b0dedc25a6ca3c19b1954c18ecd98c000232dbffec577bfba1f23bfafb9a4bf2e94b3befd5c2bbed411efbe31eb63bdf5c6fdbd90129cbd482c64bd2a1041bceb5bf7bc041709bbe8538dbba115f6bb0557aab9ff00ceb89a4bd5b864182bb7df36a2b7bea545b7ae08a2b7a1f54db777c4cfb73af671b710088cb6983ed9b678c9cab5e44287b5c738d6b5b23738b5a40fa5b5422f97b4cd11d0b45d2689b458c049b40397e0b3b55aebb398956eb36ec44cb33ac233b2fa4f9bb2df2d80b2b7c11cb285fa20b23a907eb218955db1a7239cb17be717b1677c5eb099d506b087ad96b07466e9b03b2c19
  | 7, 9 => 0xd72e01d5d72631afd6ecf6dfd5f1802ad5669d3bd4687a04d45bf9d8d43ee6d4d3e910a0d390431cd3621b8bd317b4a8d30e7a80d2d0efcdd1d9204fd1a54692d130158dd0e5aa67d0a301ded07cca77d06dac55d05aa1f7d055ee56d02833bacfb113bbcf0cfdf0cf007eb0cecd8243ceb9b6ddce143b7dcddbf9b7cd886acdcd2d8ac5cd221a8ccc591d3acbb32b5bcb738c44cb214f4fcb0b16d7cabe6fb9cab28e00ca9d12e7c9f7de49c951df9bc947e251c945605bc91bed65c80901c9c78bef9bc70007e1c5dd391fc5c8edd4c5c05a0ac5afee9bc577fa23c5734682c56630fac560cd58c53766f3c522a6e1c5035164c3a53f24c36a7cb0c362495d
  | 7, 10 => 0xeb5b6847ea8c0135ea86bbddea57d1d5ea4e0ccce9d2a346e9cd3fa4e9b1d2dae96fc3b0e824142ae81c3681e81944c6e8058559e7ff7344e7f9e7d9e74bdd42e668c321e53b8396e4cb9d88e4a791c3e47ff537e444d4e2e441dd62e412214fe3abdd9de36cade1e33aab69e3240b5ce2ad2a9ae2a48f13e23069f9e214a690e1e8d1bfe16fcc64e102f5a9e06a6c77e02ea024dfc9c29bdfc789acdfc005fcdfa6d682dedfcd84dea2a43dde6b731ade2370f6dde270a5dd8c6fafdd4a099fdcd3cf97dc66d464dbfb1c8bdb6edc8cdb47a8dbdb38df26daad7a24da208f12da12f315d9ec8cf9d9b02a17d91e700dd8ac235ad8596949d804c260d74b9fcc
  | 7, 11 => 0xfff47b90ff8b23f4ff5f3e72fe70e3f0fe3e28e3fd5d7a22fd28e004fcead502fc7af243fbabf493fb33ed66fb244aa9fb1a43defb0dc49efa1f2d9af9632c00f85763bff777cc50f737edbcf72e953df729319bf6cbb5a7f5b5b326f494a606f48dc47df2f4103cf2801299f264f621f174b058f16e1346f128040bf0efa983f0804fb8f0759afdef277cb6ef1f004ceeded269edbe51e7edb1d2a7ed555438ed10be9eece180a5ecd489f7ecb0f16cec7ab89aec6d7e53ebcbaa8cebc76511ebba789aeb7d6d97
  | 8, 0 => 0x1cca14431c923b1e1bfa5e071aea0a4d1a8a871e1a300a051a017ca419cec2211959fc7a191da05117beeb92179e92531795e897173498bd166637bb165c071915ecdf7b15c9f8f41526407d143b447a13d5d671134c04e3127e08431203cd3d11f56dd8118dea881147512f11337061111e3cd8102591bf0fc3b1df0e76db430e6d5e210dcb36fc0c773f860c0d30c80c041ed40bfe0a830bec28f30a944c7d0a6e173a0a39349c09b19a3509362f250933bcb0089092cb0833f08108194032068a02260630f1ee05a2ea1504d926380449746d0417da740335e21d02c99fc802364b0c0207384501dbcf0801203cb5011ae94c00e490f200e34df100be36b1
  | 8, 1 => 0x3a91b2743991ba1438e1339038b598033794f8c7378e462f36b8da2f3674907336703f8935758c3a357573b8353ad8eb351f28e734f24128345e83af3396ca93326090e2320ae77e31e4c1ee31cd2cc22ecb0af82e8161812e4d59812dbc729b2d85324f2d5bffcb2d0125432c54b4db2bf00e342b6edaf12adb030f2a4383fa299e18fb298a64c928e43b1e28c93b4a281f543527b71d74279ec662277001772740100c2651bd6226404a902629e4ba25050bbd24ebbc0223c8f7f1237eb47f2337f35b224ab559224177ba2197367120e0c95520d44a1520b83af5209f6777207832041f6c42e51f54e0291f1de2f31d6846c41cf51ab41cefb7121cd5a478
  | 8, 2 => 0x5530597054b7c9be549db72453af9a6d53a138d5536d36bc53064a7252f4ce4052c2d7205288adbf5259d3f6524063bc51e8ca4851b693ab5146eedb50a5f51e4fd860234fd5168d4f47666b4efcab694ef8d9b44ec5b8574e0b92d54d654bd94d625a1e4d1f0d0a4c8095824beff0934ac7908d4999d4f848fcfd0048b8799548729a874824c61847eda46b47aa86504729fcca4719203d46710d20460f73274518904744e8ce4a4464ac9d43cc3180431145a443007ac4426ce24241a5e61041a4c5f74127055140c7e707404bf1993ff68f7c3f3c68383eeef4383e8e344a3e70b6583dcde5873d421e443cecc7523c5a87423ba10b093b7a38d33ab90383
  | 8, 3 => 0x6ffad12e6fdeeb236efb5b9c6ee24f846ecbe70b6e9f6f316db13d6a6d7021b16d3d86646c7230226c2af9786be59fe46ba28d866a7dfc466990f250698745fb6905f1de68cac957687be4eb6731f4e267226952670c27f966d67f93669636966673a3f36633c4bb6524127764fe0ced640b0b2163e0daa3634f8431632cf89862c0d36d6256236e61437d3a611f4c9560e283725e9e16115e76f40d5e48a0085e46c38d5e10b92b5d9313835d220a4f5cd9d4965b642e405b104e755a3189ca59c2f26f58afec9558804da1586e33b0586cdc5d5843cc145783654a5709eed657071c3856cab36256bc14ea55eec6f455ce8c7e55ca6f1f55c29590555817c9
  | 8, 4 => 0x8639c55f85d3a58185618e778552cf1784bd3283847d64f5845112028379858d82912c53826e746481825f1680f8674380c50fac80bf2f2980808c41805cdfa17ff958f07fecd8c47fd0a08c7f4e6f717f3218677ed6088b7e439ce07e29734e7df89e587dbe67387d7af2fe7c5139427bf5a68f7be224367ba151157b71e4607b6994847b4f81ea7b34b1e67b0410d47a7d51517a73dcc57a0189a8796cd8a378b37b6278684b4e77a3a0f87761408c775fe21d76f5200b769239d87656ba3b75df2cbd75ae762f75a338447588bd35758352767579939174b9889f748f851c744b2fc673f5bfea73691db5716e180b7159ccc071246430709f29e06ffb47d6
  | 8, 5 => 0xa7325707a6c36e48a69ea38aa5b90342a53320f5a4219285a3bc95ada22ad984a1f93924a01ea3699f7083209efa078e9ea809f79e7fde839e2ebeaa9d31aa1e9d058f449c702a6a9c2c93259b1796dd9a1ae87b99f3538199e605dd99563c29980b978697e95e7b96d0746a95cf9faa95a5e4029403e07a93ef512a93ed392e93b4f31692e93b1e92e0a5cc92b76c1d92271bc392251e7690cc628290bdf7529036465c8fd5b8278e6174548dbb17a38d7050208d2c92838cf5db518ca08ee28c564a1f8bfe1f158bd5dd3d8a80765f8a5b384a8a087668898adeb088ac81ce87d44ae6878f7c00878bfb77873abcfc86ca8c4986c9be12869920c38677b9c9
  | 8, 6 => 0xc665ab70c5abd254c4fea445c4c3a943c332a38bc28895cfc2838668c25a6ca3c24a4dcbc1c961a3c1a17268c1809138c1162fb5c0b1d38bbeaa9bedbe91d0bebe7b3d42be3fcc75bd29a123bceb6dddbc493651bbec2fc5bbe65413ba15e17db94a71c2b903213fb8d96746b8c5c946b8a6039ab873dd03b7f3667ab7730209b7304f88b6e81122b6c6f64cb5416367b3a73663b34f9867b2eae545b270e6dfb1c03c6db0ba412eaf86cb7baec60e88adfd6214ad8c860fad50cfe1ad3efc7bad2b887faccc7517ac905a35ac857047abf439c8aba72f48aa8f5ebaa9dcb0daa9167427a8c21fe0a7b45779a787170ba776da72a75b7a56a7451c10a741f7d4
  | 8, 7 => 0xe4f1973be4b34988e3e7eb29e3db6be9e3bc4c74e2699555e1693461e145aa89e052c65fe04b7191dffc3c88dff6d8e6dfe85ed1dfdc66f4df995cf2df4c7c1bdf2178c2def13f23dd836026dd2676c2dcae7700db9cc1d4db78bcafdb22e5a3da67937eda3bba91d9ce1a0cd8a178c2d76b586dd7575791d6a54b75d5e9f6c8d5a17579d56e1b5dd4cda1f0d4950c5cd4029aa7d3c19d67d2cc32a8d220727dd170931fd12c9509d0a58c92d0512d86cf539ec1cf1ff9efcee4c0d7ce88a557cdfdc547cddad769cd75390ecd087d4bcb56f0a8cad798a1caa8a944c95ae30ec93813c2c8f62405c894752ec88e04d1c8056c20c78e6c5ac74fc98cc749d4ec
  | 8, 8 => 0xffcce61bff1600c5fea82cddfe1aa226fdcbb131fdae81a5fcfd74c7fc967103fbd7cab9fb7f6cb6fb10db2cfaea3f8cfad91c3efa6618c0fa3b72c5fa227f4ffa15893bf886cad6f8213c27f7e6f7f4f6434feef5d284e5f52384d6f50052a3f4ea3e47f4d53b27f412b20ef3b5d1abf3b5534ff3481209f1585dc2f11ca230f110d2ecf0cb414af08bbb4af023cf4bef463ff4ef3b14b5ee43f5cfedaeb856ed4cb68ced407379ec49cb77eb6ceaeaeb693e5bea52f08fe9b0e5b2e8f8b3cbe8b01f58e7b46f4be7919837e7484ecae6c9add1e6b6c017e682d354e5c574c0e548998ee5439b84
  | 9, 0 => 0xfbb07c3ff98822dedec9a6b6d54d50f2d292fa8ecd3d5fe9cd087d4bb2f317faaa83b7faaa179779a68b9523904481bd6ec382776992b6f763e0daa33f2081f1343d60ba31caa44b2efa422719d9378513753dcd0ebf39420a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd853080300e0398c2a98801206058553100390e030aa62007211c6154c400
  | 6, 0 => 0x2460a986000073185530c000060814a61800014c00806300000008410040400530d8008c0000e2212a61800009d4014c3000038840a98600003740a530c00000020886101000120694c3000000080208404000194c534c00000010042101001c5530c83000003405298600000010820080800c4298a69800014c3608530000298c018a600000094c534c00008ca984018000006530c830000380c2a98600000480a530c0000e4182a618000002530c83000030a60a98600006414c504c0000e430aa6180001c042508300
  | 6, 1 => 0x29820200530d9028c00008e182a6180000000000000000024a629a600002054c200c000005298a6980001c43054c30000302c2a98600000000021040c006e004a61800010860109300002b86c102600000494c320c0000a6310609800014c028c8300001b2a6100600006054c320c000060834a6180001c43054c30000238c2a9860000000c82108080000300841010014c620c130000298c0212600004614c314c00000029860100001850094c30000298ac990600005318c424c0000a61b0409800014c620c1300
  | 6, 2 => 0x841004040007985530c00008e30aa6180001c06154c30000000842004040074145530c00000930aa6180001014014c3000030a052986000070145530c000000180a6100000020694c3000038860a98600000014c03880000a600c09180001c06154c3000000c05298600005718c524c000000202841010014c620c1300001008c1026000062100404c0000e030aa6180000120094c300002988c182600000000035040400e62b060980000dd4014c30000004052986000072185530c000064034a6180001815314d300
  | 6, 3 => 0xc429862980000063054c3000000040a104040053118204c000000102841010011c6054c3000038860a986000053002304c0000a6212841800015c631093000039060a98600000181a530c00008e10240180001c85154c300
  | 7, 0 => 0x11920080000000040910000000000000000000000000002000000000000400000000000080000000000030000000000002000000e434800000000064081000006310120000000c418a40000000c10488000000000000010000000000000000000000000200000004204080000230409000000043406200000000000000600001005308000000014011000000046081200000000021020400000c15308000000000000028000031412200000000000000600000025308000000000000008000000002100
  | 7, 1 => 0x1c204000018042480000002b0649000000003806200000000b024400000011831480000002b2071000000056081200000000021020400000000000000000290a490000000600c5200000000002a20400000000000000000000000008000042084202000000500440000000810088000000014a6100000000000000000000000000020000158434800000031080900000000000000000000000000000000000000014000030aa61000000000012102000000000000000001855308000000000000000000056109200
  | 7, 2 => 0x1400002b06290000000560c120000000000000060000041530800000000040081000000000610200000000000060000016028800000000000000000000000000500000a0a8040000000000184080000000000008000000000003000000000000a00000023248000000000000008000063109200000000019020400000000000040000000000008000000108102000000000000a0000000420408000000000000800005300620000000ac1024000000190504800000031060900000000694c200
  | 7, 3 => 0xc6292400000000000000c00000000a8810000026500200000000b004400000000005440800001b040900000006154c20000000a2a984000000000000000000002c609000000002812200000000000000600000000000040000000000028000000006102000004081c400000000003840800001826010000000058122000000000000000000000000000c000000000002800000000000300000c218240000001583248000000190649000000000015102000000000000600000163148000000318a29000000020406200
  | 7, 4 => 0xc828a4000000000048408000001c0b100000006314920000000000000000000000000004000000000001000006154c200000000719240000001855308000000298091000000056109200000008c900400000000a53080000001906490000000000000050000064024400000000000840800002b207100000000010010200000a618a400000000000000c00000008408100000018c92000000080a98400000018051480000000000000080000620c1200000000529840000000000384080000182a610000000028c8200
  | 7, 5 => 0x210204000018c4248000000014a6100000000000000100000409004000000000000004000000082081000004154c200000000529a40000000000184080000000050800000054550200000006c02c400000014c04880000002b20710000000621452000000007004400000000000000c00002100710100000600c5200000004c81c400000015830480000001b0011000000053012200000000aa1040400000025308000000004031000000000000001000000529840000000c15308000000000000008000001908202
  | 7, 6 => 0x2000000021040c000000084081000000694c20000000c02124000000000000014000001c0310000000460c520000000609804000000000000000000002c09100000004250820000000001002040000098008800000000000000800006154c200000000000000600000000000080000004a4900000000000000000000000000000000158434800000023060900000000580a2000000000000006000014d0488000000000090810000000000000000000000000a0000141500800000000000000000006154c200
  | 7, 7 => 0x6000018c51480000000006408100000019492000000000000006000014c048800000000000000000006154c200000000000000a00000000000040000014011000000053012200000000000000a000001a4208080000298a4900000000294c20000000ac21a400000018c5148000000034a61000000000000005000000001420000000022148000000000840810000000000003000004ca00400000000000000c0000000000028000000000001000000b19040000000000384080000308409000000000000001
  | 7, 8 => 0xc41824000000000038400000002ca690000000000000050000084212404000000000000400000000000000000000000030000084804400000000000000c00000000000000000514022000000007004400000000000000400000000000000000360812000000000210204000000000000000000148690000000000000030000000000006000000000000400000000000080000530c8200000000100c400000000204880000002306090000000039492000000000004200000000000000c0000000000008000026500200
  | 7, 9 => 0x2000014c53480000000008008100000560c1200000000302440000000020188000000014a610000000000000050000007014400000000000001400002b0869000000000000003000000000000200000000000000000000000018000063149200000000000000a0000000000008000001403100000000000000100000c62a24000000000000000000000000001800000388520000000ac81c40000000000084080000000000018000000108102000000000000000000000000040000000000018000043412200
  | 7, 10 => 0xa4292400000018051480000001020510000000000c010000000c428a4000000000320408000001c84900000002048020000000602984000000000000000000028a07100000000010c102000000021820400001515408000000298609000000000000003000006c02c40000001090188000000218a6100000005301220000000a6192400000000000000c000000000002800000694c20000000c0212400000000e018800000001c0910000000460c5200000000700440000000c15308000000000000000000000000000
  | 7, 11 => 0xa32480000002b0849000000036081200000000000000400000000284080000000000018000000080100000008429840000000000544080000000000018000000000003000000b21a4000000000000004000000000000000006414520000000c628a4000000000000014000010209100000000000000000000000000060000100404800000021886900000000000a10200000002082040000000000004000021042101000000000000300000c62124000000000000000000002c011000000000000003
  | 7, 12 => 0x2102040000000000004000001c0b100000006314920000000a61904000000000008400000021aa610000000000000050000000000008000001a530800000000000001800000280220000000c418a4000000159038800000002c0310000000000000030000000218204000010d53080000000246490000000620c12000000000000000000000000000c0000000000000000000000002000000129840000000002004080000310a29000000000000002000006c102400000000000000c0000000800810000000080102
  | 7, 13 => 0x200001515408000000000000000000036016200000000000000a0000000000008000029803100000006254c2000000000000000000000000000c00002986410000000000000050000000000008000014c53480000000000000280000008c1200000000000000600000004204080000318a2900000004250820000000ac182400000018c424800000001ca61000000000000001000000000000a00000020488000000230609000000000104102000000000000a00000023148000000000050810000000000003
  | 7, 14 => 0x20000000000004000000000000800000181220000000ac18a4000000118204800000001c0510000000530c5200000000000000a0000000000014000000005080000000000210200000070044000000000000008000000000000800006154c20000000a619040000000000000000000014031000000020480200000000000000600000000284080000298a0900000000008410200000072984000000081200800000000000000800002041620000000a619040000000814208080000232a61000000000000001
  | 7, 15 => 0xa0000000038400000000000000800000294920000000000000020000000210408000001c01100000004254c200000000000000400000c1530800000000084081000005314d2000000007182400000018553080000003088490000000008062000000040a98400000000000001400000000708000000000000010000000000006000000021040c000002c649000000003812200000000000000a00000994008000000310629000000000000001000006080c4000000000000000000001c629000000062141200
  | 7, 16 => 0x14204000000e058800000000000001800000000000000000c828a400000000000001400000000a881000000000000200000a619240000000000000080000000000008000000108102000000929240000000000384000000320a090000000560c9200000000100c40000001004048000000218869000000000000003000000500440000000c153080000002b04090000000620c520000000000142000000000000014000000001081000006254c200000000b00440000000004104080000290a49000000060145200
  | 7, 17 => 0xb00c400000018830480000000000000080000000000010000000000008000000000000000000000708000000320c920000000002002040000000000014000021886900000002141220000000ac18a40000000000000140000000000000000036081200000000000000600000025308000000310a290000000001001020000001190400000000000000400003006290000000000000010000040a98400000014c5348000000014429000000000812200000008c18240000000000000080000004a61000000000002102
  | 7, 18 => 0xc2a984000000000200408000000000002800004250820000000c0a9840000000060488000000300849000000000812200000008481440000000004104080000182a6100000005140a2000000000000002000000e028800000000000002800006314920000000a6004400000000e05880000000048410100000530c8200000000000000200001804248000000000000008000000000003000000500c400000000a0488000000000840810000000000001000000500440000000004304080000004a61000000000000005
  | 7, 19 => 0x1485248000000300a290000000530062000000000000000000014c320800000001ca610000000000000000000000000000000000e32080000000000a88100000304c0200000000b29240000000c832480000000000000280000631452000000000000000000014d008800000030aa6100000005300620000000848244000000158424800000023240100000000000610200000031904000000145048800000001c09100000005640e200000000000000600000000284080000298a69000000000000000
  | 7, 20 => 0xa0a80400000000000000000000000000280000531492000000000024204000018c424800000031062900000000000000100000001002040000000000004000000000001800000588520000000000000040000000000000000000040081000006414520000000000000000000000000014000001484101000004608120000000000000000000151530800000000000000800004010120000000a600c400000010c43480000002b2071000000000000000000000000000800000000000140000300629000000005802200
  | 7, 21 => 0x6000000042040800000000708100000304c020000000ac1024000000016018800000002c091000000000000004000000b004400000014c534800000000000000800006154c200000000002a2040000000210408000000000000800000394d200000000000000a000014c214800000000003081000000094c2000000000014200000000000000c0000310a2900000000580a200000000000000a000014d0188000000000000000000000108102000000000000000001855308000000000000028000000000001
  | 7, 22 => 0x14c018800000029809100000000094c200000008c18a40000000000484080000298a69000000000000000000000000000a0000109420800000029840100000000294c2000000000000006000000000000c0000004869000000000000001000004ca0040000001090588000000000840810000051416200000000702c400000000000000c000000000000800000000000500000001082040000000000000000029864100000006154c20000000c8282400000014c21480000001b20510000000560c9200
  | 7, 23 => 0x146090000000038022000000000210204000000000000c0000000000000000000000004000000502440000000000000040000212a61000000000806200000000518a4000000000000010000028aa6100000000394c20000000c628240000000c832480000000000000080000560c5200
  | 8, 0 => 0x20220000000000000080000000800800000000000002000000029820000000000584000000000848800000000000002000000000420000000000084080000000000008000000000001000000029820000000000000080000000000010000000145100000000001420400000000000000000000a808000000000000020000000000004000000000000c00000000000000000000161000000000000004000000000000400000000000280000000161000000000024204000000000000c0000000000018000000041100
  | 8, 1 => 0x420000000000000000000000010800000000000003000000000000000000000000040000000000018000000000005000000029820000000000484000000000090800000000000000000000000000400000000284000000000000018000000000005000000001420000000000000000000000000010000000000001000000000000a0000000400408000000001080000000000a100000000000c20000000000000000000000848800000000000002000000000420000000005304000000000010800000000108102
  | 8, 2 => 0xa000000000000c000000007080000000000000500000000000060000000000008000000000000800000004110000000000000060000000430408000000042081000000000e100000000000c200000000000000c000000007080000000000000300000000000040000000018400000000000000000000000000100000000000000000000038400000000060080000000000a102000000020a200000000000000400000000000280000000000010000000218200000000001840000000000908000000000c9100
  | 8, 3 => 0x2c2000000000320400000000001081000000000a100000000002420000000000000080000000010810000000000000000000002c200000000000000c0000000868800000000000003000000020220000000000000040000000a48800000000085100000000001c20000000003144000000000000028000000000003000000028a20000000000184000000000010810000000000003000000000000400000004204000000000000010000000150100000000029820000000000000000000000808800000000041100
  | 8, 4 => 0x200000000384000000000a60800000000002100000000020a2000000000018408000000000001000000008110000000000000040000000514400000000000000000000014c10000000002a020000000000000000000000000028000000000002000000029a200000000000000800000000108000000000000020000000000002000000000001400000008208100000000000000000000024200000000000000c0000000070800000000000002000000000000400000000584000000000000028000000000000
  | 8, 5 => 0x21820000000000484000000000648800000000000005000000000000a0000000000014000000000001800000000a100000000000000000000000184080000000000008000000148100000000000000a0000000530400000000000002800000000210000000002922000000000420408000000005081000000000a100000000029a200000000000000c00000006288000000000000050000000298200000000002840800000000000180000000021000000000190200000000000000c0000000a60800000000141100
  | 8, 6 => 0x6000000003840000000000b080000000000e1020000000000006000000005440800000000308000000000c1100000000002420000000000384000000000000018000000016100000000000000200000000184080000000a488000000000061000000000004200000000004840000000006008000000001091000000000004200000000003840800000000000000000000021000000000000004000000000001400000000000000000000000030000000000002000000000000800000000a881000000010c100
  | 8, 7 => 0x6000000000000c000000001080000000000000500000000000020000000530400000000000000000000000e100000000021a20000000000000140000000010800000000000005000000000000a0000000530400000000003080000000000a10000000000000020000000000014000000000000000000008110000000000000020000000038400000000080080000000014d100000000000000600000000584000000000840800000000000003000000000000400000000000000000000010800000000006100
  | 8, 8 => 0x242000000000324400000000007081000000000a10000000000000040000000000014000000086880000000014d100000000002a204000000000001400000000a8810000000016100000000001c200000000004840800000000000100000000000000000000190204000000002840000000006088000000000c11000000000000000000000001840800000000000180000000000030000000000004000000000000800000000b0800000000002102000000019020000000000000140000000000010000000000001
  | 8, 9 => 0x298200000000031440000000000708000000000000030000000298200000000000000c0000000840810000000012100000000001c2000000000514400000000003080000000000e102000000029820000000000484000000000a08800000000000001000000000000000000000384000000000090810000000000001000000018020000000000000140000000428800000000108100000000000420000000000284000000000000010000000002100000000000000200000004304000000000000028000000000005
  | 8, 10 => 0x8000000000001000000000e10000000000000000000000038400000000042880000000000000200000002122000000000000004000000000001800000000000200000000000020000000420408000000009080000000000000100000000000060000000000014000000084080000000000000500000002982000000000520400000000064880000000010810200000000142040000000504400000000000001000000000a100000000000000600000005444000000000828800000000140100
  | 8, 11 => 0x28220000000000084000000000070800000000140100000000002a20400000000184080000000000028000000016100000000000c204000000053440000000000b0800000000081100000000000000400000000000000000000000008000000000001000000010020000000000484000000000000018000000002100000000002c20000000003144000000000090810000000000000000000019020000000000000040000000000018000000000002000000000000400000005244000000000868800000000000002
  | 8, 12 => 0x1420000000004244000000000000008000000000005000000000000200000000000000000000050800000000000001000000000000600000005204000000000a608000000000000030000000200200000000020040800000006088000000000c01000000000000006000000053040000000000508000000000c510000000000042000000000058400000000000000000000000e102000000000000a0000000000004000000007081000000000a100000000029820000000000544080000000000008000000108102
  | 8, 13 => 0x242040000000204400000000003080000000015110000000002982000000000000008000000000001800000000e100000000001420000000000084000000000090800000000000003000000000000000000000000140000000000018000000151100000000000c2000000000500400000000007080000000001210000000000000000000000000014000000005080000000014c100000000000c2000000000530400000000000001000000000000300000000242000000000000004000000084880000000000a100
  | 8, 14 => 0x400000000484080000000400800000000000000000000018220000000004204080000000000010000000000001000000000000a00000000000080000000000028000000145100000000000000600000000000000000000000008000000000001000000002c20000000005404000000000010800000000006100000000000000a00000000000080000000648800000000148100000000000000000000001044000000000428800000000012102000000002420000000002044000000000000008000000012100
  | 8, 15 => 0x2802000000000530400000000000000000000000e100000000000420000000000384080000000000010000000080100000000002c200000000000000c0000000030800000000012100000000002a20400000000000000000000000000000000000001000000000000a000000000000c0000000640800000000012100000000000c2040000000058400000000000000000000000a102000000000000200000000284000000000000000000000000003000000001420000000000584000000000808800000000108102
  | 8, 16 => 0x2982000000000000008000000000001800000000000200000000000020000000000008000000000001800000000000000000000000060000000008408000000042880000000000a100000000000000000000005304000000000090800000000000002000000000000200000004204080000000000010000000000003000000000000a00000005304000000000828800000000002100000000001420000000000084080000000000008000000016100000000000000400000004004000000000000000000000151100
  | 8, 17 => 0x9080000000000a100000000002c2000000000038400000000000001000000000a102000000028a200000000052440000000000b0800000000080100000000000000400000000000140000000000010000000000003000000000c2000000000038400000000000001000000010010000000000000020000000058400000000003080000000010d100000000000000200000000000080000000090800000000000003
  | 9, 0 => 0x80000000000010000000000000000000000000000000000000000000000000000000000000002000000000000400000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z7_720 : ∀ i, 720 ≤ i → i < 733 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 733 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 497 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 497 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (7264337620376755503868324247332421503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 3]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_97088__k11_aux

theorem PEqualNP.Outside.V_meta_97088__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7264337620376755503868324247332421503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7264337620376755503868324247332421503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97088__k11_aux.upper, PEqualNP.Outside.V_meta_97088__k11_aux.lower⟩
