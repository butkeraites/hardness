# Hardness HTTP API image.
#
# Single-stage: every runtime dependency (numpy, fastapi, uvicorn, pydantic,
# redis) ships prebuilt manylinux wheels, so — unlike sirom, which compiles a
# C++ extension — no build toolchain or builder stage is needed.

FROM python:3.11-slim

ENV PYTHONUNBUFFERED=1 \
    PIP_NO_CACHE_DIR=1 \
    PIP_DISABLE_PIP_VERSION_CHECK=1

WORKDIR /app

# Install runtime dependencies first (cached layer independent of source).
COPY requirements-api.txt ./
RUN pip install -r requirements-api.txt

# Install the package itself (deps already satisfied above).
COPY pyproject.toml README.md ./
COPY hardness_fechado.py hardness_com_sampling.py ./
COPY hardness_service ./hardness_service
RUN pip install --no-deps .

# Run as an unprivileged user.
RUN useradd --create-home --uid 10001 appuser
USER appuser

EXPOSE 8000

# Healthcheck via stdlib (slim has no curl).
HEALTHCHECK --interval=30s --timeout=3s --start-period=10s --retries=3 \
    CMD python -c "import urllib.request,sys; sys.exit(0 if urllib.request.urlopen('http://localhost:8000/health').status==200 else 1)"

# Single worker: the job store is in-process (the ProcessPoolExecutor still
# parallelizes jobs). See hardness_service/jobs.py for the Redis scale-out path.
CMD ["uvicorn", "hardness_service.app:app", "--host", "0.0.0.0", "--port", "8000"]
