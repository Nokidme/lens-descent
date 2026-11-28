"""Finite-dimensional reading of the unitarity theorem (DaggerOptic.agda).  Needs numpy.

S = K (x) A with K = C^2, A = C^3.  An optic with constant complement is <psi | phi>,
phi = psi^{-1}.  In finite dimensions two optics are equal in the coend iff their actions
x |-> phi (1 (x) x) psi  on End(A) agree.

  * psi = g (x) h, h unitary, g only invertible : the optic is self-adjoint, and the
    construction in the proof (slice projection E, isometry j, n = j^dagger i0,
    u = (n (x) 1) psi) gives a unitary presenting the same optic, although psi is not unitary.
  * psi = g (x) h, h not a multiple of a unitary : lawful but not self-adjoint.

Run:  python3 dagger_lens.py
"""
import numpy as np

rng = np.random.default_rng(0)
dK, dA = 2, 3
IK, IA = np.eye(dK), np.eye(dA)


def dag(M):
    return M.conj().T


def rand(n):
    return rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))


def unitary(n):
    return np.linalg.qr(rand(n))[0]


units = [np.outer(IA[a], IA[b]) for a in range(dA) for b in range(dA)]


def act(l, r):
    return [r @ np.kron(IK, x) @ l for x in units]


def same(P, Q):
    return all(np.allclose(a, b) for a, b in zip(P, Q))


pt = IA[:, [0]]  # isometric point of A


def run(g, h, label):
    psi = np.kron(g, h)
    phi = np.linalg.inv(psi)
    selfadj = same(act(psi, phi), act(dag(phi), dag(psi)))
    print(f"{label}: self-adjoint = {selfadj}")
    if not selfadj:
        return
    i0 = phi @ np.kron(IK, pt)        # K -> S
    q0 = np.kron(IK, dag(pt)) @ psi   # S -> K
    E = i0 @ q0
    assert np.allclose(E @ E, E) and np.allclose(dag(E), E), "E is not a projection"
    w, V = np.linalg.eigh(E)
    j = V[:, w > 0.5]                 # isometry onto the image of E
    assert np.allclose(dag(j) @ j, IK) and np.allclose(j @ dag(j), E)
    n = dag(j) @ i0
    u = np.kron(n, IA) @ psi
    one = np.eye(dK * dA)
    print("   u unitary:", np.allclose(dag(u) @ u, one) and np.allclose(u @ dag(u), one),
          "| same optic:", same(act(psi, phi), act(u, dag(u))),
          "| psi itself unitary:", np.allclose(dag(psi) @ psi, one))


if __name__ == "__main__":
    run(rand(dK), unitary(dA), "g invertible, h unitary    ")
    run(rand(dK), rand(dA), "g invertible, h not unitary")
